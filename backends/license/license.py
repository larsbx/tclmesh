"""Trusted product-key service for TclMesh's licensed-decrypt API."""

import base64
from contextlib import closing
import hashlib
import json
import os
from pathlib import Path
import re
import sqlite3
import sys
import time

from cryptography.exceptions import InvalidSignature, InvalidTag
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PublicKey
from cryptography.hazmat.primitives.ciphers.aead import AESGCM


PAYMENT_TYPE = "tclmesh.payment.v1"
PRODUCT_AAD = b"tclmesh.product.v1"
SCOPE = ("deployment", "license_id", "language_id", "holder", "artifact_sha256")
PAYMENT_FIELDS = set(SCOPE) | {
    "type", "payment_id", "status", "amount_minor", "currency",
    "generation", "expires_at", "use_limit",
}


class Refused(Exception):
    """A stable public error code, without payment, key, or ciphertext data."""


def identifier(value):
    return isinstance(value, str) and re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9._:@/-]{0,159}", value) is not None


def positive(value):
    return type(value) is int and 0 < value < 2**63


def payment_message(receipt):
    if not isinstance(receipt, dict) or receipt.keys() != PAYMENT_FIELDS:
        raise Refused("PAYMENT_FORMAT")
    if receipt["type"] != PAYMENT_TYPE or receipt["status"] != "settled":
        raise Refused("PAYMENT_FORMAT")
    if not all(identifier(receipt[field]) for field in (*SCOPE, "payment_id", "currency")):
        raise Refused("PAYMENT_FORMAT")
    if not re.fullmatch("[A-Z]{3}", receipt["currency"]):
        raise Refused("PAYMENT_FORMAT")
    if not re.fullmatch("[0-9a-f]{64}", receipt["artifact_sha256"]):
        raise Refused("PAYMENT_FORMAT")
    if not all(positive(receipt[field]) for field in ("amount_minor", "generation", "expires_at", "use_limit")):
        raise Refused("PAYMENT_FORMAT")
    return json.dumps(receipt, sort_keys=True, separators=(",", ":")).encode("ascii")


def seal(key, plaintext):
    nonce = os.urandom(12)
    return nonce + AESGCM(key).encrypt(nonce, plaintext, PRODUCT_AAD)


class Ledger:
    def __init__(self, path, deployment, clock=None):
        if not identifier(deployment):
            raise Refused("DEPLOYMENT")
        self.uri = Path(path).resolve().as_uri()
        self.deployment = deployment
        self.clock = clock if clock is not None else lambda: int(time.time())

    def initialize(self):
        with closing(sqlite3.connect(self.uri + "?mode=rwc", uri=True)) as db, db:
            db.execute("BEGIN IMMEDIATE")
            db.execute("CREATE TABLE IF NOT EXISTS ledger (id INTEGER PRIMARY KEY CHECK (id = 1), "
                       "deployment TEXT NOT NULL, high_water INTEGER NOT NULL)")
            db.execute("CREATE TABLE IF NOT EXISTS grants (id TEXT PRIMARY KEY, "
                       "receipt TEXT NOT NULL, remaining INTEGER NOT NULL CHECK (remaining >= 0))")
            db.execute("CREATE TABLE IF NOT EXISTS payments (id TEXT PRIMARY KEY, receipt TEXT NOT NULL)")
            db.execute("CREATE TABLE IF NOT EXISTS uses (license TEXT, request TEXT, "
                       "PRIMARY KEY (license, request))")
            db.execute("INSERT OR IGNORE INTO ledger VALUES (1, ?, 0)", (self.deployment,))
            self._high_water(db)

    def _high_water(self, db):
        row = db.execute("SELECT deployment, high_water FROM ledger WHERE id = 1").fetchone()
        if row is None or row[0] != self.deployment:
            raise Refused("DEPLOYMENT")
        return row[1]

    def _transact(self, operation, *args):
        with closing(sqlite3.connect(self.uri + "?mode=rw", uri=True)) as db, db:
            db.execute("BEGIN IMMEDIATE")
            high_water = self._high_water(db)
            now = self.clock()
            if not positive(now) or now < high_water:
                raise Refused("CLOCK")
            db.execute("UPDATE ledger SET high_water = ? WHERE id = 1", (now,))
            # Refusals also persist time. An observed deadline remains expired
            # after a restart or rollback of the wall clock.
            result, error = operation(db, now, *args)
        if error is not None:
            raise Refused(error)
        return result

    def renew(self, encoded_receipt, signature, public_key):
        try:
            receipt = json.loads(encoded_receipt)
        except (ValueError, UnicodeError) as exc:
            raise Refused("PAYMENT_FORMAT") from exc
        message = payment_message(receipt)
        if message != encoded_receipt:
            raise Refused("PAYMENT_FORMAT")
        try:
            Ed25519PublicKey.from_public_bytes(public_key).verify(signature, message)
        except (ValueError, InvalidSignature) as exc:
            raise Refused("PAYMENT_SIGNATURE") from exc
        if receipt["deployment"] != self.deployment:
            raise Refused("DEPLOYMENT")
        return self._transact(self._renew, receipt, message.decode("ascii"))

    @staticmethod
    def _renew(db, now, receipt, message):
        payment_id = receipt["payment_id"]
        old_payment = db.execute("SELECT receipt FROM payments WHERE id = ?", (payment_id,)).fetchone()
        if old_payment is not None:
            if old_payment[0] == message:
                return "duplicate", None
            return None, "PAYMENT_REPLAY"
        license_id = receipt["license_id"]
        row = db.execute("SELECT receipt FROM grants WHERE id = ?", (license_id,)).fetchone()
        previous = json.loads(row[0]) if row else None
        if previous and any(previous[field] != receipt[field] for field in SCOPE):
            return None, "LICENSE_SCOPE"
        generation = previous["generation"] + 1 if previous else 1
        if receipt["generation"] != generation:
            return None, "GENERATION"
        if receipt["expires_at"] <= max(now, previous["expires_at"] if previous else 0):
            return None, "DEADLINE"
        db.execute("INSERT INTO payments VALUES (?, ?)", (payment_id, message))
        db.execute("INSERT INTO grants VALUES (?, ?, ?) ON CONFLICT(id) DO UPDATE "
                   "SET receipt = excluded.receipt, remaining = excluded.remaining",
                   (license_id, message, receipt["use_limit"]))
        return "renewed", None

    @staticmethod
    def _claim(db, now, license_id, request, artifact, lineage):
        row = db.execute("SELECT receipt, remaining FROM grants WHERE id = ?", (license_id,)).fetchone()
        if row is None:
            return None, "UNLICENSED"
        grant, remaining = json.loads(row[0]), row[1]
        if grant["artifact_sha256"] != artifact or (grant["language_id"], grant["holder"]) not in lineage:
            return None, "LICENSE_SCOPE"
        if now >= grant["expires_at"]:
            return None, "EXPIRED"
        claimed = db.execute("SELECT 1 FROM uses WHERE license = ? AND request = ?",
                             (license_id, request)).fetchone()
        if claimed:
            return None, "REQUEST_REPLAY"
        if remaining == 0:
            return None, "EXHAUSTED"
        db.execute("INSERT INTO uses VALUES (?, ?)", (license_id, request))
        db.execute("UPDATE grants SET remaining = remaining - 1 WHERE id = ?", (license_id,))
        return grant["generation"], None

    @staticmethod
    def _release(db, now, license_id, generation):
        grant = json.loads(db.execute("SELECT receipt FROM grants WHERE id = ?", (license_id,)).fetchone()[0])
        if now >= grant["expires_at"]:
            return None, "EXPIRED"
        if generation != grant["generation"]:
            return None, "GENERATION"
        return None, None

    def decrypt(self, license_id, request, ciphertext, lineage, key):
        if not identifier(license_id) or not identifier(request):
            raise Refused("REQUEST_FORMAT")
        digest = hashlib.sha256(ciphertext).hexdigest()
        generation = self._transact(self._claim, license_id, request, digest, lineage)
        # The charge is committed before invoking the key service. A failed or
        # interrupted attempt never refunds it or makes its request retryable.
        try:
            plaintext = AESGCM(key).decrypt(ciphertext[:12], ciphertext[12:], PRODUCT_AAD)
        except (InvalidTag, ValueError) as exc:
            raise Refused("DECRYPTION") from exc
        self._transact(self._release, license_id, generation)
        return plaintext


def serve(args):
    command, database, deployment = args[:3]
    ledger = Ledger(database, deployment)
    if command == "init":
        ledger.initialize()
        return "ready"
    lines = sys.stdin.buffer.read().splitlines()
    if command == "renew":
        (message, signature) = (base64.b64decode(line, validate=True) for line in lines)
        return ledger.renew(message, signature, Path(args[3]).read_bytes())
    if command == "decrypt":
        ciphertext = base64.b64decode(lines[0], validate=True)
        lineage = [tuple(base64.b64decode(field, validate=True).decode("utf-8")
                         for field in line.split(b" ")) for line in lines[1:]]
        plaintext = ledger.decrypt(args[4], args[5], ciphertext, lineage, Path(args[3]).read_bytes())
        return base64.b64encode(plaintext).decode("ascii")
    raise Refused("REQUEST_FORMAT")


if __name__ == "__main__":
    if sys.argv[1:2] == ["seal"]:
        try:
            if len(sys.argv) != 4:
                raise ValueError("expected key and plaintext paths")
            sys.stdout.buffer.write(seal(Path(sys.argv[2]).read_bytes(), Path(sys.argv[3]).read_bytes()))
        except (ValueError, OSError):
            sys.exit("could not seal product")
    else:
        try:
            print("ok " + serve(sys.argv[1:]))
        except Refused as exc:
            print("error " + str(exc))
        except (ValueError, OSError, sqlite3.Error, IndexError):
            print("error SERVICE_UNAVAILABLE")
