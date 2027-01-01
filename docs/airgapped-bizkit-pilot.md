# Air-gapped BizKit inventory pilot

The buyer runs one encrypted TclMesh language that checks availability against
a synthetic, read-only BizKit stock snapshot. The seller reconciles payments
outside the air gap and issues signed receipts. The buyer imports the encrypted
language and the receipts and executes the workflow from a local console. The
only business output is the available quantity. The fictional stock has 10 kg
on hand and 3 kg reserved, so a request for 7 kg returns `7`.
[Workflow and seller-side Stripe setup](stripe-bizkit-pilot.md)

## Hardware and trust

Use a no-wireless Raspberry Pi Compute Module 5 Lite and a carrier without
routed Ethernet or other networking hardware. Fit a supported SPI TPM 2.0 with
persistent NV and a battery-backed I²C RTC. A PCF8523 with the
`dtoverlay=i2c-rtc,pcf8523` overlay is a candidate. Confirm that the installed
kernel exposes that RTC and supports both `RTC_RD_TIME` and `RTC_VL_READ`. Use
the carrier manufacturer's TPM overlay and confirm `/dev/tpmrm0`. Pi secure-boot
provisioning and the device tree are specific to the selected carrier and image.

The customer provisions the signed boot image, controls the console and
physical custody, and restricts time setting, TPM ownership, and filesystem
access to trusted operators. Use a customer-approved, integrity-verified image
containing the staged TclMesh runtime, Tcl 8.6, Tcllib, Python 3,
`python3-cryptography`, `tpm2-tools`, and the RTC tooling. Prepare the image
before bringing it into the isolated environment. Keep shell history, core
dumps and swap from retaining credentials or plaintext. For a deployment bound
to one unit, give it a fresh deployment ID and a dedicated product key.

Build the runtime tree from the reviewed checkout with
`sh examples/bizkit-inventory/stage-appliance.sh /path/to/new-stage` and add it
to the signed image at `/opt/tclmesh`. The staging command copies the buyer
runtime and excludes the plaintext workflow, Stripe bridge, and test fixtures.

The credential directory is separate from restorable buyer storage. Load it
from customer-controlled custody into a private runtime location such as
`/run/tclmesh-pilot/credentials` on each boot. It holds four raw files:

| File | Purpose |
| --- | --- |
| `product.key` | Dedicated 32-byte AES key for the encrypted language |
| `payment.pub` | Independently verified 32-byte seller Ed25519 public key |
| `nv.auth` | Random 32-byte runtime authorization for this TPM NV index |
| `nv.seed` | Enrolled 32-byte starting value from this TPM NV index |

The pilot checks the RTC directly, independent of the Linux wall clock. It
refuses use when the read fails, the device lacks validity reporting, the RTC
reports a fault, or the time precedes the ledger watermark. Set and verify UTC
against a customer-approved reference at commissioning. Measure drift and
verify that the RTC stays valid through a cold power cycle. The pilot relies on
the integrity and accuracy of the installed clock and trusted boot image.
Its key files are available to the trusted operator while running.

## Commission one unit

At a trusted console, use a fresh NV index from the customer-approved owner
range. The example uses `0x0154434d`. Set the TPM owner authorization during
provisioning and keep it and TPM clear privileges out of the runtime
credentials. The following commands assume the owner authorization file has
already been provisioned at the indicated private path. Use an empty buyer
state directory and a fresh credentials directory.

```sh
umask 077
state=/var/lib/tclmesh-pilot
credentials=/run/tclmesh-pilot/credentials
index=0x0154434d
owner_auth=/run/tclmesh-provision/tpm-owner.auth
install -d -m 0700 "$state" "$credentials"
openssl rand -out "$credentials/nv.auth" 32
tpm2_nvdefine -T device:/dev/tpmrm0 -C o -P "file:$owner_auth" \
  -g sha256 -s 32 -a 'nt=extend|authread|authwrite' \
  -p "file:$credentials/nv.auth" "$index"
openssl rand 32 | tpm2_nvextend -T device:/dev/tpmrm0 -P "file:$credentials/nv.auth" -i - "$index"
tpm2_nvread -T device:/dev/tpmrm0 -P "file:$credentials/nv.auth" -s 32 -o "$credentials/nv.seed" "$index"
```

Keep the four credential files together under customer custody for future
boots. Keep this TPM index on this unit for the lifetime of the deployment.
Initialization consumes the enrolled starting value. An absent ledger after
commissioning is a fault and cannot start over under the same index.

Build both representations from the same workflow source on the seller side.
The binary contains the precompiled TclMesh manifest in a versioned binary
frame. The buyer validates the frame and loads the manifest as data.

```sh
repo=/path/to/tclmesh
example="$repo/examples/bizkit-inventory"
umask 077
tclsh "$example/compile-inventory.tcl" "$example/availability.tclmesh" > inventory.bin
python3 "$repo/backends/license/license.py" seal product.key "$example/availability.tclmesh" > inventory.sealed
python3 "$repo/backends/license/license.py" seal product.key inventory.bin > inventory-binary.sealed
sha256sum inventory.sealed inventory-binary.sealed
```

Put only both sealed files, the synthetic `stock.tcldict` snapshot, and signed
receipt packets into the buyer's approved transfer path. Keep the plaintext
source and compiled manifest on the seller/build side. Disable general-purpose
media mounting on the buyer and use the customer's approved import process.
Each Stripe invoice offer uses the deployment ID below, the language ID printed
at initialization, `buyer:inventory`, and `inventory-availability`. Set the
`artifacts` object to the two sealed SHA-256 digests, keyed by `source` and
`binary`. The bridge signs one v2 receipt with both digests, the deadline and
the use budget. Keep both sealed files fixed across renewals.

From the trusted image, set `rtc` to the provisioned RTC, `deployment` to the
ID assigned to this unit, and `repo` to the installed runtime tree. The
systemd transient unit provides a second network boundary and a restrictive
file creation mask.

```sh
repo=/opt/tclmesh
deployment=inventory-pi-buyer-001
rtc=/dev/rtc1
run_pilot() {
  systemd-run --wait --pipe --collect --quiet \
    -p PrivateNetwork=yes -p RestrictAddressFamilies=AF_UNIX \
    -p NoNewPrivileges=yes -p UMask=0077 \
    /usr/bin/tclsh "$repo/examples/bizkit-inventory/on-prem.tcl" \
    "$state" --airgap "$deployment" "$credentials" "$rtc" "$index" "$@"
}
run_pilot initialize
run_pilot renew "$state/initial.receipt"
run_pilot check check-1 north-coop flour kg dock 7 "$state/stock.tcldict" source
run_pilot renew "$state/second.receipt"
run_pilot check check-2 north-coop flour kg dock 7 "$state/stock.tcldict" binary
```

## Acceptance and recovery

The TPM commit binds the canonical contents and schema of the SQLite license
ledger. A stale, deleted, or modified ledger fails closed. Restore only the
exact current snapshot if available. After a TPM advance with no matching
durable SQLite commit, quarantine the unit and reconcile the issued licenses
out of band. Commission a new deployment and key only after resolving the
previous entitlement. A committed decryption attempt consumes the request ID
and use even if the unit loses power before returning a result.

Run `python3 -B -m unittest discover -s tests -p 'test*license.py' -v`. CI
simulates Stripe events and uses real signed receipts and ciphertext. The
appliance suite runs both formats against the same deadline and budget,
checks format substitution and cross-format request replay, restores, deletes,
and edits SQLite state, and sends SIGKILL
to the backend before TPM advance, after TPM advance and before SQLite commit,
and after the use commit. It also runs the TPM commands against swtpm and
checks the Linux RTC interface with deterministic time and fault inputs.

The physical commissioning checks are separate. Record the module SKU, carrier,
TPM, RTC, image digest, and console outputs. With the radios and network ports
absent, confirm that a restored buyer disk is refused by the original TPM,
that a cold power cut cannot restore a committed use, and that a powered-off
unit boots after the RTC deadline and refuses both formats. With a one-use
grant, confirm that using either format exhausts the other. Confirm that a valid
signed renewal works and that a damaged receipt or exact duplicate adds no uses. Verify
battery-fault rejection and apply the customer's approved media retention or
sanitization procedure when the pilot ends.
