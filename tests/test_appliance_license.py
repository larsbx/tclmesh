import base64
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import shutil
import socket
import sqlite3
import struct
import subprocess
import tempfile
import time
import unittest
from unittest.mock import patch

from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
from cryptography.hazmat.primitives.ciphers.aead import AESGCM

from test_stripe_license import FIRST, NOW, ROOT, SECOND, SECRET, StripeFixtures, event, fixture, signature
from appliance import ClockUnavailable, NvAnchor, RTC_RD_TIME, RTC_VL_READ, rtc_seconds
from license import Ledger, Refused, payment_message, seal
from stripe_bridge import ReceiptOutbox, Reconciler


# The fixture replaces only the hardware boundary. It lives outside the buyer
# disk so restoring that disk does not restore the TPM or the battery clock.
DEVICE_FIXTURE = r"""
import hashlib
import os
from pathlib import Path
import signal
import sys

sys.path.insert(0, os.environ["PILOT_BACKEND"])
import license as backend

hardware = Path(os.environ["PILOT_HARDWARE"])
interruption = os.environ.get("PILOT_INTERRUPTION")

def clock(device):
    data = (hardware / "utc").read_text()
    if data == "invalid":
        raise backend.ClockUnavailable
    return int(data)

class Anchor:
    def __init__(self, index, credentials):
        self.path = hardware / "nv"

    def seed(self):
        return (hardware / "seed").read_bytes()

    def read(self):
        return self.path.read_bytes()

    def extend(self, digest):
        if interruption == "before-extend" and sys.argv[1] == "decrypt":
            os.kill(os.getpid(), signal.SIGKILL)
        with self.path.open("r+b") as nv:
            old = nv.read()
            nv.seek(0)
            nv.write(hashlib.sha256(old + digest).digest())
            nv.flush()
            os.fsync(nv.fileno())
        if interruption == "after-extend" and sys.argv[1] == "decrypt":
            os.kill(os.getpid(), signal.SIGKILL)

class Ledger(backend.Ledger):
    def _transact(self, operation, *args, **kwargs):
        result = super()._transact(operation, *args, **kwargs)
        if interruption == "after-claim" and operation == self._claim:
            os.kill(os.getpid(), signal.SIGKILL)
        return result

backend.rtc_seconds = clock
backend.NvAnchor = Anchor
backend.Ledger = Ledger
try:
    print("ok " + backend.serve(sys.argv[1:]))
except backend.Refused as exc:
    print("error " + str(exc))
except backend.ClockUnavailable:
    print("error CLOCK")
"""

TCL_FIXTURE = r"""
lassign $argv root driver
set argv [lrange $argv 2 end]
lappend auto_path $root
package require tclmesh
set ::tclmesh::license::driver $driver
source [file join $root examples bizkit-inventory on-prem.tcl]
"""


class ApplianceLicenseTest(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        self.buyer = self.root / "buyer"
        self.hardware = self.root / "hardware"
        self.credentials = self.root / "secrets"
        self.runtime = self.root / "runtime"
        example = ROOT / "examples/bizkit-inventory"
        subprocess.run(["sh", example / "stage-appliance.sh", self.runtime], check=True)
        self.assertFalse((self.runtime / "examples/bizkit-inventory/availability.tclmesh").exists())
        self.assertFalse((self.runtime / "backends/license/stripe_bridge.py").exists())
        self.assertFalse((self.runtime / "examples/bizkit-inventory/compile-inventory.tcl").exists())
        for directory in (self.buyer, self.hardware, self.credentials):
            directory.mkdir()
        self.database = self.buyer / "licenses.sqlite"
        self.deployment = "inventory-pi-fixture-001"
        seed = os.urandom(32)
        (self.hardware / "seed").write_bytes(seed)
        (self.hardware / "nv").write_bytes(seed)
        self.set_clock(NOW)
        self.env = dict(os.environ, PILOT_HARDWARE=str(self.hardware),
                        PILOT_BACKEND=str(self.runtime / "backends/license"))

        self.driver = self.root / "driver.py"
        self.driver.write_text(DEVICE_FIXTURE)
        self.cli = self.root / "cli.tcl"
        self.cli.write_text(TCL_FIXTURE)

        signer = Ed25519PrivateKey.generate()
        (self.credentials / "payment.pub").write_bytes(signer.public_key().public_bytes_raw())
        key = AESGCM.generate_key(bit_length=256)
        (self.credentials / "product.key").write_bytes(key)
        ciphertext = seal(key, (example / "availability.tclmesh").read_bytes())
        compiled = subprocess.check_output(["tclsh", example / "compile-inventory.tcl",
                                            example / "availability.tclmesh"])
        binary = seal(key, compiled)
        self.sealed_source = self.buyer / "inventory.sealed"
        self.sealed_binary = self.buyer / "inventory-binary.sealed"
        self.sealed_source.write_bytes(ciphertext)
        self.sealed_binary.write_bytes(binary)
        self.snapshot = self.buyer / "stock.tcldict"
        self.stock = (example / "stock.tcldict").read_bytes()
        self.snapshot.write_bytes(self.stock)

        language = self.pilot("initialize")
        binding = {
            "deployment": self.deployment, "language_id": language,
            "artifacts": {"source": hashlib.sha256(ciphertext).hexdigest(),
                          "binary": hashlib.sha256(binary).hexdigest()},
        }
        terms = {
            FIRST: fixture(expires_at=NOW + 10) | binding,
            SECOND: fixture(generation=2, expires_at=NOW + 30, uses=2) | binding,
        }
        for offer in terms.values():
            del offer["artifact_sha256"]
        self.signer = signer
        stripe = StripeFixtures()
        stripe.add(FIRST)
        stripe.add(SECOND)
        outbox = ReceiptOutbox(self.root / "seller.sqlite")
        bridge = Reconciler(stripe, outbox, {"livemode": False, "invoices": terms}, signer)
        self.receipts = {}
        for invoice in terms:
            body = event(invoice)
            self.assertEqual(bridge.webhook(body, signature(body), SECRET, NOW), "issued")
            self.receipts[invoice] = self.root / (invoice + ".receipt")
            with self.receipts[invoice].open("wb") as output:
                subprocess.run(["python3", ROOT / "backends/license/stripe_bridge.py", "export",
                                "--outbox", self.root / "seller.sqlite", invoice],
                               stdout=output, check=True)

    def set_clock(self, value):
        (self.hardware / "utc").write_text(str(value))

    def pilot(self, *args, error=None, interruption=""):
        command = ["tclsh", self.cli, self.runtime, self.driver, self.buyer, "--airgap",
                   self.deployment, self.credentials, "/dev/rtc1", "0x0154434d", *args]
        run = subprocess.run(command, capture_output=True, text=True, timeout=10,
                             env=dict(self.env, PILOT_INTERRUPTION=interruption))
        if error:
            self.assertNotEqual(run.returncode, 0)
            self.assertEqual(run.stdout, "")
            self.assertEqual(run.stderr.strip(), "TCLMESH LICENSE " + error)
        else:
            self.assertEqual(run.returncode, 0, run.stderr)
        return run.stdout.strip()

    def check(self, request, format="source", **options):
        return self.pilot("check", request, "north-coop", "flour", "kg", "dock", "7",
                          self.snapshot, *([format] if format else []), **options)

    def test_swapped_artifacts_and_legacy_entry_point_cannot_spend_paired_grant(self):
        self.pilot("renew", self.receipts[FIRST])
        source = self.sealed_source.read_bytes()
        self.sealed_source.write_bytes(self.sealed_binary.read_bytes())
        self.check("shared", error="LICENSE_SCOPE")
        self.sealed_source.write_bytes(source)
        self.check("shared", format=None, error="LICENSE_SCOPE")
        self.assertEqual(self.check("shared", format="binary"), "7")
        self.check("shared", error="REQUEST_REPLAY")
        self.check("next", error="EXHAUSTED")

    def test_renewal_rejects_manifest_tampering_and_artifact_rebinding(self):
        self.pilot("renew", self.receipts[FIRST])
        original_message, original_signature = self.receipts[SECOND].read_bytes().splitlines()
        fields = json.loads(base64.b64decode(original_message))
        changed = self.root / "changed-artifacts.receipt"
        fields["artifacts"]["binary"] = hashlib.sha256(b"a different sealed binary").hexdigest()
        message = payment_message(fields)
        changed.write_bytes(base64.b64encode(message) + b"\n" + original_signature + b"\n")
        self.pilot("renew", changed, error="PAYMENT_SIGNATURE")
        changed.write_bytes(base64.b64encode(message) + b"\n"
                            + base64.b64encode(self.signer.sign(message)) + b"\n")
        self.pilot("renew", changed, error="LICENSE_SCOPE")
        self.assertEqual(self.pilot("renew", self.receipts[SECOND]), "renewed")

    def test_restored_missing_and_edited_ledger_refuse_without_consuming_another_use(self):
        self.assertEqual(self.pilot("renew", self.receipts[FIRST]), "renewed")
        past = self.database.read_bytes()
        self.assertEqual(self.check("first"), "7")
        current = self.database.read_bytes()
        nv = (self.hardware / "nv").read_bytes()
        self.database.write_bytes(past)
        self.check("restored", error="LEDGER_ANCHOR")
        self.database.unlink()
        self.pilot("initialize", error="LEDGER_ANCHOR")
        self.database.write_bytes(current)
        with sqlite3.connect(self.database) as db:
            db.execute("UPDATE grants SET remaining = 1")
        self.check("edited", error="LEDGER_ANCHOR")
        self.assertEqual((self.hardware / "nv").read_bytes(), nv)
        self.database.write_bytes(current)
        self.check("next", format="binary", error="EXHAUSTED")
        self.assertEqual(self.snapshot.read_bytes(), self.stock)

    def test_power_loss_after_committed_claim_keeps_request_and_slot_spent(self):
        self.pilot("renew", self.receipts[FIRST])
        self.check("cut", interruption="after-claim", error="SERVICE_UNAVAILABLE")
        self.check("cut", format="binary", error="REQUEST_REPLAY")
        self.assertEqual(self.pilot("renew", self.receipts[FIRST]), "duplicate")
        self.check("next", error="EXHAUSTED")

    def test_power_loss_before_tpm_write_leaves_request_retryable(self):
        self.pilot("renew", self.receipts[FIRST])
        self.check("cut", interruption="before-extend", error="SERVICE_UNAVAILABLE")
        self.assertEqual(self.check("cut"), "7")
        self.check("next", error="EXHAUSTED")

    def test_power_loss_between_tpm_and_sqlite_commits_locks_decryption_and_renewal(self):
        self.pilot("renew", self.receipts[FIRST])
        self.check("cut", interruption="after-extend", error="SERVICE_UNAVAILABLE")
        self.check("cut", error="LEDGER_ANCHOR")
        self.pilot("renew", self.receipts[SECOND], error="LEDGER_ANCHOR")

    def test_offline_expiry_and_authenticated_signed_renewal(self):
        self.pilot("renew", self.receipts[SECOND], error="GENERATION")
        self.pilot("renew", self.receipts[FIRST])
        self.set_clock("invalid")
        self.check("invalid", error="CLOCK")
        self.set_clock(NOW + 10)
        self.check("deadline-source", error="EXPIRED")
        self.check("deadline-binary", format="binary", error="EXPIRED")
        self.set_clock(NOW + 9)
        self.check("clock-set-back", error="CLOCK")
        self.set_clock(NOW + 11)
        changed = self.root / "changed.receipt"
        message, _ = self.receipts[SECOND].read_bytes().splitlines()
        changed.write_bytes(message + b"\n" + b"AAAA\n")
        self.pilot("renew", changed, error="PAYMENT_SIGNATURE")
        self.assertEqual(self.pilot("renew", self.receipts[SECOND]), "renewed")
        self.assertEqual(self.check("new-1"), "7")
        self.assertEqual(self.pilot("renew", self.receipts[SECOND]), "duplicate")
        self.assertEqual(self.check("new-2", format="binary"), "7")
        self.check("no-refill", error="EXHAUSTED")


class DeviceAdapterTest(unittest.TestCase):
    def test_linux_rtc_reads_utc_and_requires_validity_ioctl(self):
        packed_time = struct.pack("=9i", 5, 4, 3, 2, 0, 127, 0, 0, 0)
        with tempfile.NamedTemporaryFile() as device:
            def ioctl(file, command, buffer):
                self.assertEqual(file.name, device.name)
                self.assertEqual(len(buffer), {RTC_RD_TIME: 36, RTC_VL_READ: 4}[command])
                return packed_time if command == RTC_RD_TIME else bytes(4)

            with patch("appliance.fcntl.ioctl", side_effect=ioctl):
                self.assertEqual(rtc_seconds(device.name),
                                 datetime(2027, 1, 2, 3, 4, 5, tzinfo=timezone.utc).timestamp())
            with patch("appliance.fcntl.ioctl", side_effect=[packed_time, struct.pack("=I", 1)]):
                with self.assertRaises(ClockUnavailable):
                    rtc_seconds(device.name)
            with patch("appliance.fcntl.ioctl", side_effect=[packed_time, OSError("unsupported")]):
                with self.assertRaises(ClockUnavailable):
                    rtc_seconds(device.name)

    @unittest.skipUnless(shutil.which("swtpm") and shutil.which("tpm2_nvdefine"),
                         "swtpm and tpm2-tools are required for the TPM command integration")
    def test_real_tpm_commands_against_swtpm(self):
        with tempfile.TemporaryDirectory() as path:
            directory = Path(path)
            # The swtpm TCTI connects to the next port for its control socket.
            for _ in range(20):
                with socket.socket() as server, socket.socket() as control:
                    server.bind(("127.0.0.1", 0))
                    port = server.getsockname()[1]
                    try:
                        control.bind(("127.0.0.1", port + 1))
                    except (OSError, OverflowError):
                        continue
                break
            else:
                self.fail("could not reserve adjacent loopback ports for swtpm")
            simulator = subprocess.Popen([
                "swtpm", "socket", "--tpm2", "--tpmstate", "dir=" + path,
                "--server", f"type=tcp,bindaddr=127.0.0.1,port={port}",
                "--ctrl", f"type=tcp,bindaddr=127.0.0.1,port={port + 1}",
                "--flags", "not-need-init,startup-clear",
            ])
            try:
                for _ in range(100):
                    if simulator.poll() is not None:
                        self.fail("swtpm exited before accepting TPM commands")
                    try:
                        with socket.create_connection(("127.0.0.1", port + 1), timeout=0.1):
                            break
                    except OSError:
                        time.sleep(0.02)
                else:
                    self.fail("swtpm control socket did not start")
                tcti = f"swtpm:host=127.0.0.1,port={port}"
                index = "0x0154434d"
                auth = directory / "nv.auth"
                auth.write_bytes(os.urandom(32))
                define = Path(shutil.which("tpm2_nvdefine"))
                result = subprocess.run([define, "-T", tcti, "-C", "o",
                                         "-g", "sha256", "-s", "32", "-a", "nt=extend|authread|authwrite",
                                         "-p", f"file:{auth}", index], text=True, capture_output=True, timeout=15)
                self.assertEqual(result.returncode, 0, result.stderr)
                anchor = NvAnchor(index, directory, tcti=tcti, tools_dir=define.parent)
                seed_input = os.urandom(32)
                anchor.extend(seed_input)
                seed = hashlib.sha256(bytes(32) + seed_input).digest()
                self.assertEqual(anchor.read(), seed)
                (directory / "nv.seed").write_bytes(seed)
                self.assertEqual(anchor.seed(), seed)
                db = directory / "buyer.sqlite"
                ledger = Ledger(db, "bizkit-onprem", lambda: NOW, anchor)
                ledger.initialize()
                self.assertNotEqual(anchor.read(), seed)
                snapshot = db.read_bytes()
                fields = fixture() | {"type": "tclmesh.payment.v1", "status": "settled", "payment_id": FIRST}
                del fields["customer"]
                receipt = payment_message(fields)
                signer = Ed25519PrivateKey.generate()
                self.assertEqual(ledger.renew(receipt, signer.sign(receipt), signer.public_key().public_bytes_raw()),
                                 "renewed")
                db.write_bytes(snapshot)
                with self.assertRaisesRegex(Refused, "LEDGER_ANCHOR"):
                    ledger.initialize()
            finally:
                simulator.terminate()
                simulator.wait(timeout=5)


if __name__ == "__main__":
    unittest.main()
