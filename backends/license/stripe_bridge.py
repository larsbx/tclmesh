"""Seller-side Stripe reconciliation and durable TclMesh receipt export."""

import argparse
import base64
from contextlib import closing
import hashlib
import hmac
import json
from pathlib import Path
import re
import sqlite3
import sys
import time
from urllib.error import HTTPError, URLError
from urllib.parse import urlencode
from urllib.request import HTTPRedirectHandler, Request, build_opener
from wsgiref.simple_server import make_server

from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey

from license import ARTIFACT_FIELDS, PAYMENT_FIELDS, Refused, payment_message


STRIPE_API_VERSION = "2025-03-31.basil"
EVENTS = {"invoice.paid", "invoice.payment_succeeded"}
MAX_BODY = 1024 * 1024
OFFER_FIELDS = (PAYMENT_FIELDS - {"type", "status", "payment_id"}) | {"customer"}


class InvalidWebhook(Exception):
    pass


class StripeUnavailable(Exception):
    pass


class SettlementPending(Exception):
    pass


def stripe_id(value, prefix):
    return isinstance(value, str) and re.fullmatch(prefix + r"_[a-zA-Z0-9]{1,120}", value) is not None


def unique_object(fields):
    result = dict(fields)
    if len(result) != len(fields):
        raise ValueError("duplicate JSON field")
    return result


def parse_json(raw):
    return json.loads(raw, object_pairs_hook=unique_object)


def verify_webhook(raw, signature, secret, now):
    if not signature or len(signature) > 4096 or not secret:
        raise InvalidWebhook
    timestamp = []
    candidates = []
    for entry in signature.split(","):
        name, _, value = entry.strip().partition("=")
        if name == "t":
            timestamp.append(value)
        if name == "v1" and re.fullmatch(r"[0-9a-f]{64}", value):
            candidates.append(value)
    if len(timestamp) != 1 or not re.fullmatch(r"[0-9]{1,12}", timestamp[0]):
        raise InvalidWebhook
    if abs(now - int(timestamp[0])) > 300:
        raise InvalidWebhook
    message = timestamp[0].encode("ascii") + b"." + raw
    expected = hmac.new(secret, message, hashlib.sha256).hexdigest()
    if not any(hmac.compare_digest(expected, candidate) for candidate in candidates):
        raise InvalidWebhook
    try:
        event = parse_json(raw)
    except (ValueError, UnicodeError) as exc:
        raise InvalidWebhook from exc
    if not isinstance(event, dict) or event.get("object") != "event" or not stripe_id(event.get("id"), "evt"):
        raise InvalidWebhook
    return event


class NoRedirect(HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


class Stripe:
    def __init__(self, api_key):
        self.api_key = api_key
        self.opener = build_opener(NoRedirect)

    def get(self, path, **query):
        url = "https://api.stripe.com/v1/" + path
        if query:
            url += "?" + urlencode(query)
        request = Request(url, headers={
            "Authorization": "Bearer " + self.api_key,
            "Stripe-Version": STRIPE_API_VERSION,
            "Accept": "application/json",
        })
        try:
            with self.opener.open(request, timeout=10) as response:
                raw = response.read(MAX_BODY + 1)
                if len(raw) > MAX_BODY:
                    raise StripeUnavailable
                value = parse_json(raw)
        except (HTTPError, URLError, OSError, ValueError) as exc:
            raise StripeUnavailable from exc
        if not isinstance(value, dict):
            raise StripeUnavailable
        return value


def checked_offer(invoice_id, terms):
    if not stripe_id(invoice_id, "in") or not isinstance(terms, dict):
        raise ValueError("invalid Stripe invoice binding")
    payment_type = next((kind for kind, field in ARTIFACT_FIELDS.items()
                         if terms.keys() == OFFER_FIELDS | {field}), None)
    if payment_type is None:
        raise ValueError("invalid Stripe invoice binding")
    if not stripe_id(terms["customer"], "cus"):
        raise ValueError("invalid Stripe customer binding")
    receipt = {field: value for field, value in terms.items() if field != "customer"}
    receipt.update(type=payment_type, status="settled", payment_id="stripe:" + invoice_id)
    try:
        return payment_message(receipt)
    except Refused as exc:
        raise ValueError("invalid Stripe invoice binding") from exc


class ReceiptOutbox:
    def __init__(self, path):
        self.path = Path(path).resolve().as_uri()
        with closing(sqlite3.connect(self.path + "?mode=rwc", uri=True)) as db, db:
            db.execute("CREATE TABLE IF NOT EXISTS receipts (invoice TEXT PRIMARY KEY, "
                       "deployment TEXT NOT NULL, license TEXT NOT NULL, generation INTEGER NOT NULL, "
                       "packet BLOB NOT NULL, UNIQUE (deployment, license, generation))")

    def get(self, invoice_id):
        with closing(sqlite3.connect(self.path + "?mode=ro", uri=True)) as db:
            row = db.execute("SELECT packet FROM receipts WHERE invoice = ?", (invoice_id,)).fetchone()
            return row[0] if row else None

    def record(self, invoice_id, terms, packet):
        with closing(sqlite3.connect(self.path + "?mode=rw", uri=True)) as db, db:
            db.execute("BEGIN IMMEDIATE")
            db.execute("INSERT OR IGNORE INTO receipts VALUES (?, ?, ?, ?, ?)", (
                invoice_id, terms["deployment"], terms["license_id"], terms["generation"], packet,
            ))
            row = db.execute("SELECT packet FROM receipts WHERE invoice = ?", (invoice_id,)).fetchone()
            if row is None or row[0] != packet:
                raise ValueError("another payment already binds this license generation")


class Reconciler:
    def __init__(self, stripe, outbox, offers, signer):
        if not isinstance(offers, dict) or set(offers) != {"livemode", "invoices"}:
            raise ValueError("invalid Stripe offers configuration")
        if type(offers["livemode"]) is not bool or not isinstance(offers["invoices"], dict):
            raise ValueError("invalid Stripe offers configuration")
        self.stripe = stripe
        self.outbox = outbox
        self.livemode = offers["livemode"]
        self.offers = offers["invoices"]
        self.messages = {invoice: checked_offer(invoice, terms) for invoice, terms in self.offers.items()}
        self.signer = signer

    def _paid_allocations(self, invoice_id, currency):
        query = {"invoice": invoice_id, "status": "paid", "limit": 100}
        seen = set()
        allocations = {}
        while True:
            page = self.stripe.get("invoice_payments", **query)
            rows = page.get("data")
            if page.get("object") != "list" or not isinstance(rows, list):
                raise StripeUnavailable
            for row in rows:
                if not isinstance(row, dict):
                    raise StripeUnavailable
                identity = row.get("id")
                payment = row.get("payment")
                amount = row.get("amount_paid")
                if (row.get("object") != "invoice_payment" or not stripe_id(identity, "inpay")
                        or identity in seen or row.get("invoice") != invoice_id
                        or row.get("livemode") is not self.livemode or row.get("status") != "paid"
                        or row.get("currency") != currency or type(amount) is not int or amount <= 0
                        or not isinstance(payment, dict) or payment.get("type") != "payment_intent"
                        or not stripe_id(payment.get("payment_intent"), "pi")):
                    return {}
                seen.add(identity)
                intent = payment["payment_intent"]
                allocations[intent] = allocations.get(intent, 0) + amount
            if page.get("has_more") is False:
                return allocations
            if page.get("has_more") is not True or not rows:
                raise StripeUnavailable
            query["starting_after"] = rows[-1]["id"]

    def _captured(self, identity, amount, currency, customer):
        intent = self.stripe.get("payment_intents/" + identity, **{"expand[]": "latest_charge"})
        charge = intent.get("latest_charge")
        received = intent.get("amount_received")
        if not (intent.get("object") == "payment_intent" and intent.get("id") == identity
                and intent.get("livemode") is self.livemode and intent.get("currency") == currency
                and intent.get("customer") == customer and intent.get("status") == "succeeded"
                and type(received) is int and received >= amount and isinstance(charge, dict)):
            return False
        captured = charge.get("amount_captured")
        refunded = charge.get("amount_refunded")
        return (charge.get("object") == "charge" and stripe_id(charge.get("id"), "ch")
                and charge.get("payment_intent") == identity
                and charge.get("livemode") is self.livemode and charge.get("currency") == currency
                and charge.get("status") == "succeeded" and charge.get("paid") is True
                and charge.get("captured") is True and type(captured) is int and captured >= amount
                and type(refunded) is int and refunded == 0 and charge.get("refunded") is False
                and charge.get("disputed") is False)

    def reconcile(self, invoice_id):
        if invoice_id not in self.offers:
            return "ignored"
        terms = self.offers[invoice_id]
        old = self.outbox.get(invoice_id)
        if old is not None:
            # Preserve the original signed receipt through duplicate events and key changes.
            if old.partition(b"\n")[0] == base64.b64encode(self.messages[invoice_id]):
                return "duplicate"
            raise ValueError("stored receipt and configured invoice binding disagree")
        invoice = self.stripe.get("invoices/" + invoice_id)
        amount = terms["amount_minor"]
        currency = terms["currency"].lower()
        customer = terms["customer"]
        if (invoice.get("object") != "invoice" or invoice.get("id") != invoice_id
                or invoice.get("livemode") is not self.livemode or invoice.get("customer") != customer
                or invoice.get("currency") != currency or type(invoice.get("amount_due")) is not int
                or invoice["amount_due"] != amount):
            raise ValueError("Stripe invoice does not match its offer")
        if invoice.get("status") != "paid":
            return "waiting"
        if (type(invoice.get("amount_remaining")) is not int or invoice["amount_remaining"] != 0
                or type(invoice.get("amount_paid")) is not int or invoice["amount_paid"] != amount):
            raise ValueError("Stripe invoice paid amount does not match its offer")
        allocations = self._paid_allocations(invoice_id, currency)
        if sum(allocations.values()) != amount:
            raise SettlementPending
        if not all(self._captured(intent, allocation, currency, customer)
                   for intent, allocation in allocations.items()):
            raise SettlementPending
        message = self.messages[invoice_id]
        signature = self.signer.sign(message)
        packet = base64.b64encode(message) + b"\n" + base64.b64encode(signature) + b"\n"
        self.outbox.record(invoice_id, terms, packet)
        return "issued"

    def webhook(self, raw, signature, secret, now):
        event = verify_webhook(raw, signature, secret, now)
        if event.get("account") or event.get("context") or event.get("livemode") is not self.livemode:
            raise InvalidWebhook
        kind = event.get("type")
        if not isinstance(kind, str):
            raise InvalidWebhook
        if kind not in EVENTS:
            return "ignored"
        data = event.get("data")
        invoice = data.get("object") if isinstance(data, dict) else None
        if not isinstance(invoice, dict) or invoice.get("object") != "invoice" or not stripe_id(invoice.get("id"), "in"):
            raise InvalidWebhook
        return self.reconcile(invoice["id"])


def application(reconciler, secret, clock=time.time):
    def handle(environ, start_response):
        status, reply = "404 Not Found", "not_found"
        if environ.get("REQUEST_METHOD") == "POST" and environ.get("PATH_INFO") == "/stripe/webhook":
            size = environ.get("CONTENT_LENGTH", "")
            if not re.fullmatch(r"[0-9]{1,10}", size) or not 0 < int(size) <= MAX_BODY:
                status, reply = "400 Bad Request", "invalid_body"
            else:
                try:
                    raw = environ["wsgi.input"].read(int(size))
                    reply = reconciler.webhook(raw, environ.get("HTTP_STRIPE_SIGNATURE"), secret, int(clock()))
                    status = "200 OK"
                except InvalidWebhook:
                    status, reply = "400 Bad Request", "invalid_webhook"
                except ValueError:
                    status, reply = "422 Unprocessable Entity", "invoice_binding"
                except (StripeUnavailable, SettlementPending, OSError, sqlite3.Error):
                    status, reply = "503 Service Unavailable", "reconciliation_pending"
        payload = (reply + "\n").encode("ascii")
        start_response(status, [("Content-Type", "text/plain"), ("Content-Length", str(len(payload)))])
        return [payload]
    return handle


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    for command in ("serve", "reconcile"):
        subparser = sub.add_parser(command)
        for name in ("outbox", "offers", "stripe-key-file", "signer-key-file"):
            subparser.add_argument("--" + name, required=True)
        if command == "serve":
            subparser.add_argument("--webhook-secret-file", required=True)
            subparser.add_argument("--port", default=8765, type=int)
        else:
            subparser.add_argument("invoice")
    export = sub.add_parser("export")
    export.add_argument("--outbox", required=True)
    export.add_argument("invoice")
    args = parser.parse_args()
    if args.command == "export":
        # Open the preexisting outbox read-only. Export never creates a ledger.
        uri = Path(args.outbox).resolve().as_uri() + "?mode=ro"
        with closing(sqlite3.connect(uri, uri=True)) as db:
            row = db.execute("SELECT packet FROM receipts WHERE invoice = ?", (args.invoice,)).fetchone()
        if row is None:
            parser.exit(1, "invoice has no signed receipt\n")
        sys.stdout.buffer.write(row[0])
        return
    reconciler = Reconciler(Stripe(Path(args.stripe_key_file).read_text().strip()),
                           ReceiptOutbox(args.outbox), parse_json(Path(args.offers).read_bytes()),
                           Ed25519PrivateKey.from_private_bytes(Path(args.signer_key_file).read_bytes()))
    if args.command == "reconcile":
        try:
            print(reconciler.reconcile(args.invoice))
        except (StripeUnavailable, SettlementPending):
            parser.exit(1, "Stripe capture is unavailable or full settlement is pending\n")
    else:
        secret = Path(args.webhook_secret_file).read_bytes().strip()
        if not secret.startswith(b"whsec_"):
            parser.error("webhook secret must be a Stripe endpoint secret")
        with make_server("127.0.0.1", args.port, application(reconciler, secret)) as server:
            server.serve_forever()


if __name__ == "__main__":
    main()
