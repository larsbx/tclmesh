"""Trusted product-key service for TclMesh's licensed-decrypt API."""

import base64
from contextlib import closing
from functools import partial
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

from appliance import ClockUnavailable, HardwareUnavailable, NvAnchor, rtc_seconds


PAYMENT_TYPE = "tclmesh.payment.v1"
RELEASE_PAYMENT_TYPE = "tclmesh.payment.v2"
ASSESSMENT_TYPE = "tclmesh.assessment.v1"
PRODUCT_AAD = b"tclmesh.product.v1"
SCOPE = ("deployment", "license_id", "language_id", "holder")
ARTIFACT_FIELDS = {PAYMENT_TYPE: "artifact_sha256", RELEASE_PAYMENT_TYPE: "artifacts"}
ARTIFACT_FORMATS = {"source", "binary"}
ASSESSMENT_FIELDS = set(SCOPE) | {"type", "artifact_sha256", "expires_at"}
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


def sha256_digest(value):
    return isinstance(value, str) and re.fullmatch("[0-9a-f]{64}", value) is not None


def payment_message(receipt):
    if not isinstance(receipt, dict) or not isinstance(receipt.get("type"), str):
        raise Refused("PAYMENT_FORMAT")
    artifact_field = ARTIFACT_FIELDS.get(receipt["type"])
    if (artifact_field is None or receipt.keys() != PAYMENT_FIELDS | {artifact_field}
            or receipt["status"] != "settled"):
        raise Refused("PAYMENT_FORMAT")
    if not all(identifier(receipt[field]) for field in (*SCOPE, "payment_id", "currency")):
        raise Refused("PAYMENT_FORMAT")
    if not re.fullmatch("[A-Z]{3}", receipt["currency"]):
        raise Refused("PAYMENT_FORMAT")
    artifacts = receipt[artifact_field]
    if receipt["type"] == PAYMENT_TYPE:
        if not sha256_digest(artifacts):
            raise Refused("PAYMENT_FORMAT")
    elif (not isinstance(artifacts, dict) or artifacts.keys() != ARTIFACT_FORMATS
          or not all(sha256_digest(digest) for digest in artifacts.values())
          or artifacts["source"] == artifacts["binary"]):
        raise Refused("PAYMENT_FORMAT")
    if not all(positive(receipt[field]) for field in ("amount_minor", "generation", "expires_at", "use_limit")):
        raise Refused("PAYMENT_FORMAT")
    return json.dumps(receipt, sort_keys=True, separators=(",", ":")).encode("ascii")


def assessment_message(grant):
    if (not isinstance(grant, dict) or grant.keys() != ASSESSMENT_FIELDS
            or grant["type"] != ASSESSMENT_TYPE
            or not all(identifier(grant[field]) for field in SCOPE)
            or not sha256_digest(grant["artifact_sha256"]) or not positive(grant["expires_at"])):
        raise Refused("ASSESSMENT_FORMAT")
    return json.dumps(grant, sort_keys=True, separators=(",", ":")).encode("ascii")


def seal(key, plaintext):
    nonce = os.urandom(12)
    return nonce + AESGCM(key).encrypt(nonce, plaintext, PRODUCT_AAD)


class Ledger:
    def __init__(self, path, deployment, clock=None, anchor=None):
        if not identifier(deployment):
            raise Refused("DEPLOYMENT")
        self.uri = Path(path).resolve().as_uri()
        self.deployment = deployment
        self.clock = clock if clock is not None else lambda: int(time.time())
        self.anchor = anchor

    def initialize(self):
        with closing(sqlite3.connect(self.uri + "?mode=rwc", uri=True)) as db, db:
            if self.anchor is not None:
                db.execute("PRAGMA synchronous = EXTRA")
                db.execute("PRAGMA trusted_schema = OFF")
            db.execute("BEGIN IMMEDIATE")
            existing = db.execute("SELECT 1 FROM sqlite_schema WHERE name = 'ledger'").fetchone()
            if self.anchor is not None and existing:
                self._check_anchor(db)
                self._high_water(db)
                return
            if self.anchor is None:
                self._check_anchor(db)
            else:
                seed = self.anchor.seed()
                if db.execute("SELECT 1 FROM sqlite_schema LIMIT 1").fetchone() or self.anchor.read() != seed:
                    raise Refused("LEDGER_ANCHOR")
            db.execute("CREATE TABLE IF NOT EXISTS ledger (id INTEGER PRIMARY KEY CHECK (id = 1), "
                       "deployment TEXT NOT NULL, high_water INTEGER NOT NULL)")
            db.execute("CREATE TABLE IF NOT EXISTS grants (id TEXT PRIMARY KEY, "
                       "receipt TEXT NOT NULL, remaining INTEGER NOT NULL CHECK (remaining >= 0))")
            db.execute("CREATE TABLE IF NOT EXISTS payments (id TEXT PRIMARY KEY, receipt TEXT NOT NULL)")
            db.execute("CREATE TABLE IF NOT EXISTS uses (license TEXT, request TEXT, "
                       "PRIMARY KEY (license, request))")
            db.execute("INSERT OR IGNORE INTO ledger VALUES (1, ?, 0)", (self.deployment,))
            self._high_water(db)
            if self.anchor is not None:
                db.execute("CREATE TABLE appliance_seal (id INTEGER PRIMARY KEY CHECK (id = 1), "
                           "parent BLOB NOT NULL CHECK (length(parent) = 32))")
                self._advance_anchor(db, seed, self._snapshot(db))

    @staticmethod
    def _snapshot(db):
        state = ["tclmesh.appliance.ledger.v1"]
        for query in (
            "SELECT type, name, tbl_name, sql FROM sqlite_schema ORDER BY name, type",
            "SELECT id, deployment, high_water FROM ledger ORDER BY id",
            "SELECT id, receipt, remaining FROM grants ORDER BY id",
            "SELECT id, receipt FROM payments ORDER BY id",
            "SELECT license, request FROM uses ORDER BY license, request",
        ):
            state.append(db.execute(query).fetchall())
        return hashlib.sha256(json.dumps(state, separators=(",", ":")).encode("ascii")).digest()

    def _check_anchor(self, db):
        has_seal = db.execute("SELECT 1 FROM sqlite_schema WHERE name = 'appliance_seal'").fetchone()
        if self.anchor is None:
            if has_seal:
                raise Refused("LEDGER_ANCHOR")
            return None
        if not has_seal:
            raise Refused("LEDGER_ANCHOR")
        row = db.execute("SELECT parent FROM appliance_seal WHERE id = 1").fetchone()
        if row is None or not isinstance(row[0], bytes) or len(row[0]) != 32:
            raise Refused("LEDGER_ANCHOR")
        digest = self._snapshot(db)
        current = self.anchor.read()
        if hashlib.sha256(row[0] + digest).digest() != current:
            raise Refused("LEDGER_ANCHOR")
        return current, digest

    def _advance_anchor(self, db, previous, digest):
        db.execute("INSERT OR REPLACE INTO appliance_seal VALUES (1, ?)", (previous,))
        # Advance before committing SQLite or returning a result. Interruption
        # in this window leaves an intentional fail-closed mismatch on restart.
        self.anchor.extend(digest)
        if self.anchor.read() != hashlib.sha256(previous + digest).digest():
            raise Refused("LEDGER_ANCHOR")

    def _high_water(self, db):
        row = db.execute("SELECT deployment, high_water FROM ledger WHERE id = 1").fetchone()
        if row is None or row[0] != self.deployment:
            raise Refused("DEPLOYMENT")
        return row[1]

    def _transact(self, operation, *args, observed_at=None):
        with closing(sqlite3.connect(self.uri + "?mode=rw", uri=True)) as db, db:
            if self.anchor is not None:
                db.execute("PRAGMA synchronous = EXTRA")
                db.execute("PRAGMA trusted_schema = OFF")
            db.execute("BEGIN IMMEDIATE")
            sealed = self._check_anchor(db)
            high_water = self._high_water(db)
            now = self.clock() if observed_at is None else observed_at
            if not positive(now) or now < high_water:
                raise Refused("CLOCK")
            db.execute("UPDATE ledger SET high_water = ? WHERE id = 1", (now,))
            # Refusals also persist time. An observed deadline remains expired
            # after a restart or rollback of the wall clock.
            result, error = operation(db, now, *args)
            if sealed is not None:
                previous, old_digest = sealed
                digest = self._snapshot(db)
                if digest != old_digest:
                    self._advance_anchor(db, previous, digest)
        if error is not None:
            raise Refused(error)
        return result

    def _verified(self, encoded, signature, public_key, canonicalize, error_prefix):
        try:
            receipt = json.loads(encoded)
        except (ValueError, UnicodeError) as exc:
            raise Refused(error_prefix + "_FORMAT") from exc
        message = canonicalize(receipt)
        if message != encoded:
            raise Refused(error_prefix + "_FORMAT")
        try:
            Ed25519PublicKey.from_public_bytes(public_key).verify(signature, message)
        except (ValueError, InvalidSignature) as exc:
            raise Refused(error_prefix + "_SIGNATURE") from exc
        if receipt["deployment"] != self.deployment:
            raise Refused("DEPLOYMENT")
        return receipt

    def renew(self, encoded_receipt, signature, public_key):
        receipt = self._verified(encoded_receipt, signature, public_key, payment_message, "PAYMENT")
        return self._transact(self._renew, receipt, encoded_receipt.decode("ascii"))

    def issue_assessment(self, encoded, signature, school_public_key):
        grant = self._verified(encoded, signature, school_public_key, assessment_message, "ASSESSMENT")
        return self._transact(self._issue_assessment, grant, encoded.decode("ascii"))

    @staticmethod
    def _issue_assessment(db, now, grant, message):
        license_id = grant["license_id"]
        row = db.execute("SELECT receipt FROM grants WHERE id = ?", (license_id,)).fetchone()
        if row is not None:
            return ("duplicate", None) if row[0] == message else (None, "LICENSE_SCOPE")
        if now >= grant["expires_at"]:
            return None, "EXPIRED"
        db.execute("INSERT INTO grants VALUES (?, ?, 1)", (license_id, message))
        return "issued", None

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
        immutable_fields = (*SCOPE, "type", ARTIFACT_FIELDS[receipt["type"]])
        if previous and any(previous.get(field) != receipt[field] for field in immutable_fields):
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
    def _claim(db, now, license_id, request, artifact, lineage, artifact_format, assessment):
        row = db.execute("SELECT receipt, remaining FROM grants WHERE id = ?", (license_id,)).fetchone()
        if row is None:
            return None, "UNLICENSED"
        grant, remaining = json.loads(row[0]), row[1]
        if (grant["type"] == ASSESSMENT_TYPE) != assessment:
            return None, "LICENSE_SCOPE"
        if artifact_format is None:
            expected = grant.get("artifact_sha256")
        else:
            expected = grant.get("artifacts", {}).get(artifact_format)
        if expected != artifact or (grant["language_id"], grant["holder"]) not in lineage:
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
        return grant.get("generation", 1), None

    @staticmethod
    def _release(db, now, license_id, generation):
        grant = json.loads(db.execute("SELECT receipt FROM grants WHERE id = ?", (license_id,)).fetchone()[0])
        if now >= grant["expires_at"]:
            return None, "EXPIRED"
        if generation != grant.get("generation", 1):
            return None, "GENERATION"
        return (now, grant["expires_at"]), None

    def decrypt(self, license_id, request, ciphertext, lineage, key, artifact_format=None, *, assessment=False):
        if (not identifier(license_id) or not identifier(request)
                or (artifact_format is not None and (assessment or artifact_format not in ARTIFACT_FORMATS))):
            raise Refused("REQUEST_FORMAT")
        digest = hashlib.sha256(ciphertext).hexdigest()
        generation = self._transact(self._claim, license_id, request, digest, lineage, artifact_format, assessment)
        # The charge is committed before invoking the key service. A failed or
        # interrupted attempt never refunds it or makes its request retryable.
        try:
            plaintext = AESGCM(key).decrypt(ciphertext[:12], ciphertext[12:], PRODUCT_AAD)
        except (InvalidTag, ValueError) as exc:
            raise Refused("DECRYPTION") from exc
        observed, deadline = self._transact(self._release, license_id, generation)
        if self.anchor is not None:
            now = self.clock()
            if not positive(now) or now < observed:
                raise Refused("CLOCK")
            if now >= deadline:
                self._transact(self._release, license_id, generation, observed_at=now)
        return plaintext


def serve(args):
    command, database, deployment = args[:3]
    argv = args[3:]
    if argv[:1] == ["--device"]:
        if len(argv) < 4:
            raise Refused("CONFIGURATION")
        rtc, index, credentials = argv[1:4]
        ledger = Ledger(database, deployment, partial(rtc_seconds, rtc), NvAnchor(index, credentials))
        argv = argv[4:]
    else:
        ledger = Ledger(database, deployment)
    if command == "init":
        ledger.initialize()
        return "ready"
    lines = sys.stdin.buffer.read().splitlines()
    if command in ("renew", "issue-assessment"):
        (message, signature) = (base64.b64decode(line, validate=True) for line in lines)
        issue = ledger.issue_assessment if command == "issue-assessment" else ledger.renew
        return issue(message, signature, Path(argv[0]).read_bytes())
    if command in ("decrypt", "decrypt-assessment"):
        ciphertext = base64.b64decode(lines[0], validate=True)
        lineage = [tuple(base64.b64decode(field, validate=True).decode("utf-8")
                         for field in line.split(b" ")) for line in lines[1:]]
        if len(argv) not in (3, 4):
            raise Refused("REQUEST_FORMAT")
        key, license_id, request, *artifact_format = argv
        plaintext = ledger.decrypt(license_id, request, ciphertext, lineage, Path(key).read_bytes(),
                                   *artifact_format, assessment=command == "decrypt-assessment")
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
        except HardwareUnavailable:
            print("error LEDGER_ANCHOR")
        except ClockUnavailable:
            print("error CLOCK")
        except (ValueError, OSError, sqlite3.Error, IndexError):
            print("error SERVICE_UNAVAILABLE")
