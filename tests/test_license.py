from concurrent.futures import ThreadPoolExecutor
import hashlib
from pathlib import Path
import subprocess
import sys
import tempfile
import time
import unittest

from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
from cryptography.hazmat.primitives.ciphers.aead import AESGCM


ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "backends/license"))
import license as backend


class LicenseTest(unittest.TestCase):
    def setUp(self):
        self.dir = tempfile.TemporaryDirectory()
        self.addCleanup(self.dir.cleanup)
        self.path = Path(self.dir.name)
        self.now = 1
        self.ledger = backend.Ledger(self.path / "license.db", "site1", lambda: self.now)
        self.ledger.initialize()
        self.signer = Ed25519PrivateKey.generate()
        self.public = self.signer.public_key().public_bytes_raw()
        self.key = AESGCM.generate_key(bit_length=256)
        self.plain = b"private product source\x00\xff"
        self.cipher = backend.seal(self.key, self.plain)
        self.lineage = [("language:2", "delegate"), ("language:1", "buyer")]

    def payment(self, **overrides):
        fields = {
            "type": backend.PAYMENT_TYPE, "status": "settled", "amount_minor": 1200,
            "currency": "USD", "license_id": "tool", "language_id": "language:1",
            "holder": "buyer", "deployment": "site1", "payment_id": "processor:receipt1",
            "generation": 1, "expires_at": 10, "use_limit": 1,
            "artifact_sha256": hashlib.sha256(self.cipher).hexdigest(),
        }
        message = backend.payment_message(fields | overrides)
        return message, self.signer.sign(message)

    def renew(self, **overrides):
        return self.ledger.renew(*self.payment(**overrides), self.public)

    def decrypt(self, request, ciphertext=None, key=None):
        return self.ledger.decrypt("tool", request, self.cipher if ciphertext is None else ciphertext,
                                   self.lineage, self.key if key is None else key)

    def test_payment_scope_replay_and_renewal(self):
        message, signature = self.payment()
        with self.assertRaisesRegex(backend.Refused, "PAYMENT_SIGNATURE"):
            self.ledger.renew(message, bytes(len(signature)), self.public)
        with self.assertRaisesRegex(backend.Refused, "DEPLOYMENT"):
            self.renew(deployment="foreign")
        self.assertEqual(self.renew(), "renewed")
        self.assertEqual(self.decrypt("first"), self.plain)
        self.assertEqual(self.renew(), "duplicate")
        with self.assertRaisesRegex(backend.Refused, "EXHAUSTED"):
            self.decrypt("second")
        with self.assertRaisesRegex(backend.Refused, "PAYMENT_REPLAY"):
            self.renew(generation=2, expires_at=20)
        with self.assertRaisesRegex(backend.Refused, "LICENSE_SCOPE"):
            self.renew(payment_id="new", generation=2, expires_at=20, holder="someone-else")
        with self.assertRaisesRegex(backend.Refused, "GENERATION"):
            self.renew(payment_id="new", generation=3, expires_at=20)
        self.assertEqual(self.renew(payment_id="new", generation=2, expires_at=20, use_limit=2), "renewed")
        with self.assertRaisesRegex(backend.Refused, "REQUEST_REPLAY"):
            self.decrypt("first")
        self.assertEqual(self.decrypt("second"), self.plain)
        self.assertEqual(self.decrypt("third"), self.plain)
        with self.assertRaisesRegex(backend.Refused, "EXHAUSTED"):
            self.decrypt("fourth")

    def test_school_grant_is_single_use_and_separate_from_payment(self):
        fields = dict(type=backend.ASSESSMENT_TYPE, deployment="site1", license_id="tool",
                      holder="buyer", language_id="language:1", expires_at=10,
                      artifact_sha256=hashlib.sha256(self.cipher).hexdigest())
        message = backend.assessment_message(fields)
        with self.assertRaisesRegex(backend.Refused, "ASSESSMENT_SIGNATURE"):
            self.ledger.issue_assessment(message, bytes(64), self.public)
        with self.assertRaisesRegex(backend.Refused, "ASSESSMENT_FORMAT"):
            payment, signature = self.payment()
            self.ledger.issue_assessment(payment, signature, self.public)
        self.assertEqual(self.ledger.issue_assessment(message, self.signer.sign(message), self.public), "issued")
        with self.assertRaisesRegex(backend.Refused, "LICENSE_SCOPE"):
            self.renew()
        with self.assertRaisesRegex(backend.Refused, "LICENSE_SCOPE"):
            self.decrypt("paid-path")
        with self.assertRaisesRegex(backend.Refused, "LICENSE_SCOPE"):
            self.ledger.decrypt("tool", "foreign", self.cipher, [("language:1", "other")],
                                self.key, assessment=True)
        self.assertEqual(self.ledger.decrypt("tool", "first", self.cipher, self.lineage,
                                             self.key, assessment=True), self.plain)
        self.assertEqual(self.ledger.issue_assessment(message, self.signer.sign(message), self.public), "duplicate")
        with self.assertRaisesRegex(backend.Refused, "EXHAUSTED"):
            self.ledger.decrypt("tool", "another", self.cipher, self.lineage, self.key, assessment=True)

        second = backend.assessment_message(fields | {"license_id": "makeup"})
        self.assertEqual(self.ledger.issue_assessment(second, self.signer.sign(second), self.public), "issued")
        self.now = 10
        with self.assertRaisesRegex(backend.Refused, "EXPIRED"):
            self.ledger.decrypt("makeup", "late", self.cipher, self.lineage, self.key, assessment=True)

    def test_concurrent_claim_entitlement_and_no_refund(self):
        self.renew(use_limit=3)
        with self.assertRaisesRegex(backend.Refused, "LICENSE_SCOPE"):
            self.decrypt("different-product", ciphertext=self.cipher + b"x")
        with self.assertRaisesRegex(backend.Refused, "DECRYPTION"):
            self.decrypt("uncertain", key=AESGCM.generate_key(bit_length=256))

        def attempt(request):
            try:
                return self.decrypt(request)
            except backend.Refused as exc:
                return str(exc)

        with ThreadPoolExecutor(max_workers=6) as workers:
            replies = list(workers.map(attempt, [f"job{i}" for i in range(6)]))
        self.assertEqual(replies.count(self.plain), 2)
        self.assertEqual(replies.count("EXHAUSTED"), 4)

    def test_deadline_at_release_persists_across_restart(self):
        self.renew(use_limit=2)
        times = iter([9, 10])
        self.ledger.clock = lambda: next(times)
        with self.assertRaisesRegex(backend.Refused, "EXPIRED"):
            self.decrypt("last-before-deadline")
        self.now = 9
        self.ledger = backend.Ledger(self.path / "license.db", "site1", lambda: self.now)
        with self.assertRaisesRegex(backend.Refused, "CLOCK"):
            self.decrypt("after-restart")
        self.now = 10
        with self.assertRaisesRegex(backend.Refused, "EXPIRED"):
            self.decrypt("at-deadline")

    def test_tcl_entrypoint_with_real_gateway_and_delegation(self):
        message, signature = self.payment(expires_at=int(time.time()) + 600)
        for name, data in {"pub": self.public, "key": self.key, "payment": message,
                           "signature": signature, "product": self.cipher}.items():
            (self.path / name).write_bytes(data)
        script = r"""
lassign $argv repo dir phase
lappend auto_path $repo
package require tclmesh
proc fixture {name} {
    set file [open [file join $::dir $name] rb]
    try {return [read $file]} finally {close $file}
}
# Reopen the exact same authority and product budget in a fresh interpreter.
set store [tclmesh store create file [file join $dir languages.tcl]]
tclmesh language use-store $store
tclmesh license configure [file join $dir license.db] site1 [file join $dir pub] [file join $dir key]
if {$phase == 1} {
    set root [tclmesh language instantiate product buyer {decrypt:tool} {decrypt:tool}]
    set delegated [tclmesh language delegate $root delegate {decrypt:tool} {decrypt:tool}]
    puts [tclmesh license renew [fixture payment] [fixture signature]]
    set bad [catch {tclmesh license decrypt tool $delegated intruder wrong [fixture product]} value opts]
    puts [dict get $opts -errorcode]
    puts [binary encode hex [tclmesh license decrypt tool $delegated delegate first [fixture product]]]
} else {
    puts [tclmesh license renew [fixture payment] [fixture signature]]
    foreach request {first next} {
        set bad [catch {tclmesh license decrypt tool language:2 delegate $request [fixture product]} value opts]
        puts [dict get $opts -errorcode]
    }
    tclmesh language revoke language:1
    set bad [catch {tclmesh license decrypt tool language:2 delegate revoked [fixture product]} value opts]
    puts [dict get $opts -errorcode]
}
"""
        program = self.path / "replay.tcl"
        program.write_text(script)
        first, second = [subprocess.check_output(["tclsh", program, ROOT, self.path, str(phase)],
                                                 text=True).splitlines() for phase in (1, 2)]
        self.assertEqual(first, ["renewed", "TCLMESH LICENSE AUTHORITY", self.plain.hex()])
        self.assertEqual(second, ["duplicate", "TCLMESH LICENSE REQUEST_REPLAY",
                                  "TCLMESH LICENSE EXHAUSTED", "TCLMESH LICENSE AUTHORITY"])


if __name__ == "__main__":
    unittest.main()
