import base64
import hashlib
import hmac
from http.client import HTTPConnection
from io import BytesIO
import json
from pathlib import Path
import subprocess
import sys
import tempfile
from threading import Thread
import time
import unittest
from unittest.mock import Mock
from wsgiref.simple_server import WSGIRequestHandler, make_server

from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
from cryptography.hazmat.primitives.ciphers.aead import AESGCM


ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "backends/license"))
from license import seal
from stripe_bridge import (
    STRIPE_API_VERSION, InvalidWebhook, ReceiptOutbox, Reconciler, SettlementPending,
    Stripe, StripeUnavailable, application, verify_webhook,
)


SECRET = b"whsec_test_only"
NOW = 1700000000
FIRST = "in_pilot1"
SECOND = "in_pilot2"
AMOUNT = 2400


def fixture(*, customer="cus_pilot", generation=1, expires_at=NOW + 100, uses=1):
    return {
        "customer": customer,
        "license_id": "inventory-availability", "language_id": "language:1",
        "holder": "buyer:inventory", "deployment": "bizkit-onprem",
        "artifact_sha256": hashlib.sha256(b"sealed").hexdigest(),
        "generation": generation, "amount_minor": AMOUNT, "currency": "USD",
        "expires_at": expires_at, "use_limit": uses,
    }


def event(invoice, *, identity="evt_1", kind="invoice.paid", live=False, **extra):
    return json.dumps({
        "object": "event", "id": identity, "type": kind, "livemode": live,
        "data": {"object": {"object": "invoice", "id": invoice, "amount_paid": 0}},
        **extra,
    }).encode("ascii")


def signature(raw, now=NOW):
    timestamp = str(now).encode("ascii")
    digest = hmac.digest(SECRET, timestamp + b"." + raw, "sha256").hex()
    return f"t={now},v1={digest}"


class StripeFixtures:
    def __init__(self):
        self.calls = []
        self.invoices = {}
        self.pages = {}
        self.intents = {}

    def add(self, invoice, *, status="paid", portions=(AMOUNT,), customer="cus_pilot"):
        self.invoices[invoice] = {
            "id": invoice, "object": "invoice", "status": status, "customer": customer,
            "amount_due": AMOUNT, "amount_paid": AMOUNT, "amount_remaining": 0,
            "livemode": False, "currency": "usd",
        }
        for index, amount in enumerate(portions):
            stem = invoice.removeprefix("in_")
            intent = f"pi_{stem}{index}"
            identity = f"inpay_{stem}{index}"
            row = {
                "object": "invoice_payment", "id": identity, "invoice": invoice,
                "livemode": False, "currency": "usd", "status": "paid", "amount_paid": amount,
                "payment": {"type": "payment_intent", "payment_intent": intent},
            }
            before = f"inpay_{stem}{index - 1}" if index else None
            self.pages[invoice, before] = {
                "object": "list", "data": [row], "has_more": index + 1 < len(portions),
            }
            self.intents[intent] = {
                "object": "payment_intent", "id": intent, "customer": customer,
                "currency": "usd", "livemode": False, "status": "succeeded",
                "amount_received": amount,
                "latest_charge": {
                    "object": "charge", "id": f"ch_{intent[3:]}", "payment_intent": intent,
                    "livemode": False, "currency": "usd", "status": "succeeded", "paid": True,
                    "captured": True, "amount_captured": amount, "amount_refunded": 0,
                    "refunded": False, "disputed": False,
                },
            }

    def get(self, path, **query):
        self.calls.append((path, query))
        group, _, identity = path.partition("/")
        if group == "invoices":
            return self.invoices[identity]
        if group == "invoice_payments":
            assert query["status"] == "paid"
            return self.pages[query["invoice"], query.get("starting_after")]
        if group == "payment_intents":
            assert query == {"expand[]": "latest_charge"}
            return self.intents[identity]
        raise AssertionError(path)


class SilentHandler(WSGIRequestHandler):
    def log_message(self, *args):
        pass


class StripeLicenseTest(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.directory = Path(temporary.name)
        self.outbox = ReceiptOutbox(self.directory / "seller.sqlite")
        self.signer = Ed25519PrivateKey.generate()
        self.stripe = StripeFixtures()
        self.stripe.add(FIRST)
        self.stripe.add(SECOND)

    def bridge(self, terms=None):
        return Reconciler(self.stripe, self.outbox,
                          {"livemode": False, "invoices": terms or {FIRST: fixture()}},
                          self.signer)

    def delivery(self, bridge, invoice, *, kind="invoice.paid", identity="evt_1"):
        raw = event(invoice, kind=kind, identity=identity)
        return bridge.webhook(raw, signature(raw), SECRET, NOW)

    def test_raw_signature_timestamp_account_and_mode(self):
        raw = event(FIRST)
        self.assertEqual(verify_webhook(raw, "v1=" + "a" * 64 + "," + signature(raw), SECRET, NOW)["id"], "evt_1")
        for body, header in [
            (raw + b" ", signature(raw)),
            (raw, signature(raw, NOW - 301)),
            (raw, signature(raw, NOW + 301)),
            (raw, f"t={NOW}," + signature(raw)),
            (raw, signature(raw).replace("v1=", "v0=")),
        ]:
            with self.subTest(header=header[:25]), self.assertRaises(InvalidWebhook):
                verify_webhook(body, header, SECRET, NOW)
        for envelope in (event(FIRST, live=True), event(FIRST, account="acct_other"), b'{"object":"event","object":"other"}'):
            with self.assertRaises(InvalidWebhook):
                self.bridge().webhook(envelope, signature(envelope), SECRET, NOW)
        self.assertEqual(self.stripe.calls, [])

    def test_reconciles_all_paid_pages_then_identical_duplicate(self):
        self.stripe.add(FIRST, portions=(900, 1500))
        bridge = self.bridge()
        self.assertEqual(self.delivery(bridge, FIRST), "issued")
        packet = self.outbox.get(FIRST)
        message, signed = (base64.b64decode(line, validate=True) for line in packet.splitlines())
        self.signer.public_key().verify(signed, message)
        receipt = json.loads(message)
        self.assertEqual(receipt["amount_minor"], AMOUNT)
        self.assertEqual(receipt["payment_id"], "stripe:" + FIRST)
        self.assertNotIn("customer", receipt)
        self.assertEqual(len(self.stripe.calls), 5)
        restarted = self.bridge()
        self.assertEqual(self.delivery(restarted, FIRST, kind="invoice.payment_succeeded", identity="evt_2"), "duplicate")
        self.assertEqual(self.outbox.get(FIRST), packet)
        self.assertEqual(len(self.stripe.calls), 5)

    def test_off_stripe_credit_partial_refund_dispute_and_scope_do_not_issue(self):
        bridge = self.bridge()
        self.assertEqual(self.delivery(bridge, "in_unbound"), "ignored")
        self.stripe.invoices[FIRST]["status"] = "open"
        self.assertEqual(self.delivery(bridge, FIRST), "waiting")
        self.stripe.invoices[FIRST]["status"] = "paid"
        for field, wrong in [("customer", "cus_other"), ("amount_due", 1), ("amount_paid", 1), ("currency", "eur")]:
            invoice = self.stripe.invoices[FIRST]
            correct = invoice[field]
            invoice[field] = wrong
            with self.assertRaises(ValueError):
                self.delivery(bridge, FIRST)
            invoice[field] = correct
        for control in ("off_stripe", "no_capture", "partial", "refund", "dispute"):
            self.stripe.add(FIRST)
            row = self.stripe.pages[FIRST, None]["data"][0]
            charge = self.stripe.intents[row["payment"]["payment_intent"]]["latest_charge"]
            if control == "off_stripe":
                row["payment"] = {"type": "payment_record"}
            if control == "no_capture":
                charge["captured"] = False
            if control == "partial":
                row["amount_paid"] = 10
            if control == "refund":
                charge["amount_refunded"] = 1
            if control == "dispute":
                charge["disputed"] = True
            with self.subTest(control=control), self.assertRaises(SettlementPending):
                self.delivery(bridge, FIRST)
            self.assertIsNone(self.outbox.get(FIRST))

    def test_two_invoices_cannot_issue_the_same_generation(self):
        bridge = self.bridge({FIRST: fixture(), SECOND: fixture()})
        self.assertEqual(bridge.reconcile(FIRST), "issued")
        with self.assertRaises(ValueError):
            bridge.reconcile(SECOND)
        self.assertIsNone(self.outbox.get(SECOND))

    def test_unavailable_stripe_preserves_webhook_for_retry(self):
        bridge = self.bridge()
        raw = event(FIRST)
        environ = {
            "REQUEST_METHOD": "POST", "PATH_INFO": "/stripe/webhook",
            "CONTENT_LENGTH": str(len(raw)), "HTTP_STRIPE_SIGNATURE": signature(raw),
            "wsgi.input": BytesIO(raw),
        }
        handler = application(bridge, SECRET, lambda: NOW)
        response = Mock()
        get = bridge.stripe.get
        bridge.stripe.get = Mock(side_effect=StripeUnavailable)
        self.assertEqual(handler(environ, response), [b"reconciliation_pending\n"])
        self.assertEqual(response.call_args.args[0], "503 Service Unavailable")
        self.assertIsNone(self.outbox.get(FIRST))
        bridge.stripe.get = get
        environ["wsgi.input"] = BytesIO(raw)
        self.assertEqual(handler(environ, response), [b"issued\n"])
        self.assertEqual(response.call_args.args[0], "200 OK")

    def test_stripe_client_uses_pinned_read_only_api(self):
        stripe = Stripe("rk_test_fixture")
        response = BytesIO(b'{"object":"invoice","id":"in_pilot1"}')
        stripe.opener = Mock()
        stripe.opener.open.return_value = response
        self.assertEqual(stripe.get("invoices/" + FIRST)["id"], FIRST)
        request = stripe.opener.open.call_args.args[0]
        self.assertEqual(request.get_method(), "GET")
        self.assertEqual(request.full_url, "https://api.stripe.com/v1/invoices/" + FIRST)
        self.assertEqual(request.get_header("Stripe-version"), STRIPE_API_VERSION)
        self.assertEqual(request.get_header("Authorization"), "Bearer rk_test_fixture")
        stripe.opener.open.side_effect = TimeoutError
        with self.assertRaises(StripeUnavailable):
            stripe.get("invoices/" + FIRST)

    def test_webhook_to_encrypted_bizkit_on_prem_expiry_and_renewal(self):
        buyer = self.directory / "buyer"
        buyer.mkdir()
        key = AESGCM.generate_key(bit_length=256)
        source = ROOT / "examples/bizkit-inventory/availability.tclmesh"
        ciphertext = seal(key, source.read_bytes())
        (buyer / "product.key").write_bytes(key)
        (buyer / "payment.pub").write_bytes(self.signer.public_key().public_bytes_raw())
        (buyer / "inventory.sealed").write_bytes(ciphertext)
        snapshot = buyer / "stock.tcldict"
        stock = b"merchant north-coop item flour unit kg location dock on_hand 10 held 3\n"
        snapshot.write_bytes(stock)
        pilot = ROOT / "examples/bizkit-inventory/on-prem.tcl"

        def run_pilot(*args, error=None):
            run = subprocess.run(["tclsh", pilot, buyer, *args], text=True, capture_output=True)
            if error is None:
                self.assertEqual(run.returncode, 0, run.stderr)
                return run.stdout.strip()
            self.assertNotEqual(run.returncode, 0)
            self.assertEqual(run.stderr.strip(), error)
            return None

        language = run_pilot("initialize")
        deadline = int(time.time()) + 8
        first = fixture(expires_at=deadline)
        second = fixture(generation=2, expires_at=deadline + 600, uses=2)
        for terms in (first, second):
            terms.update(language_id=language, artifact_sha256=hashlib.sha256(ciphertext).hexdigest())
        bridge = self.bridge({FIRST: first, SECOND: second})
        server = make_server("127.0.0.1", 0, application(bridge, SECRET), handler_class=SilentHandler)
        thread = Thread(target=server.serve_forever, daemon=True)
        thread.start()
        self.addCleanup(server.server_close)
        self.addCleanup(thread.join)
        self.addCleanup(server.shutdown)

        def post(invoice, identity="evt_1", kind="invoice.paid"):
            raw = event(invoice, identity=identity, kind=kind)
            connection = HTTPConnection("127.0.0.1", server.server_port, timeout=5)
            try:
                connection.request("POST", "/stripe/webhook", raw,
                                   {"Stripe-Signature": signature(raw, int(time.time()))})
                result = connection.getresponse()
                return result.status, result.read()
            finally:
                connection.close()

        def exported(invoice):
            path = buyer / (invoice + ".receipt")
            with path.open("wb") as stream:
                subprocess.run([sys.executable, ROOT / "backends/license/stripe_bridge.py", "export",
                                "--outbox", self.directory / "seller.sqlite", invoice],
                               stdout=stream, check=True)
            return path

        check = ("north-coop", "flour", "kg", "dock", "7", snapshot)
        self.assertEqual(post(SECOND), (200, b"issued\n"))
        second_receipt = exported(SECOND)
        run_pilot("renew", second_receipt, error="TCLMESH LICENSE GENERATION")
        self.assertEqual(post(FIRST), (200, b"issued\n"))
        first_receipt = exported(FIRST)
        self.assertEqual(run_pilot("renew", first_receipt), "renewed")
        self.assertEqual(run_pilot("check", "first", *check), "7")
        self.assertEqual(post(FIRST, identity="evt_replay", kind="invoice.payment_succeeded"),
                         (200, b"duplicate\n"))
        self.assertEqual(run_pilot("renew", first_receipt), "duplicate")
        run_pilot("check", "depleted", *check, error="TCLMESH LICENSE EXHAUSTED")
        time.sleep(max(0, deadline - time.time() + 0.1))
        run_pilot("check", "expired", *check, error="TCLMESH LICENSE EXPIRED")
        self.assertEqual(run_pilot("renew", second_receipt), "renewed")
        run_pilot("check", "first", *check, error="TCLMESH LICENSE REQUEST_REPLAY")
        run_pilot("check", "foreign", "other-coop", *check[1:], error="TCLMESH ACTION AUTHORIZATION DENIED")
        self.assertEqual(run_pilot("check", "renewed", *check), "7")
        self.assertEqual(snapshot.read_bytes(), stock)


if __name__ == "__main__":
    unittest.main()
