# Stripe-backed licenses for an on-prem BizKit language

Run the Stripe bridge at the seller's boundary and the encrypted TclMesh
language on the buyer's host. The seller gets Stripe payment evidence and signs
a license receipt. The buyer imports the signed receipt and opens the language
locally. The buyer needs the seller's verification key, the product key, and
the sealed language. Inventory records and the buyer's use ledger stay local.
For an offline Raspberry Pi with TPM-backed rollback protection and a
battery-backed deadline clock, see the [air-gapped appliance pilot](airgapped-bizkit-pilot.md).

The pilot checks whether a requested quantity fits unreserved stock at one
merchant, item, unit and location. The example projects a read-only snapshot
with the same on-hand minus active reservations semantics as BizKit's
[InventoryCore.available](https://github.com/larsbx/biz-kit/blob/f888992d1d99e0a6a9e4eee789b807891be6fd74/apps/inventory_core/lib/inventory_core.ex).
The buyer's authenticated host provides the snapshot. The example uses the
fictional merchant and stock in `examples/bizkit-inventory/stock.tcldict`.
The seller's processor boundary follows
[BizKit PaymentPort](https://github.com/larsbx/biz-kit/blob/f888992d1d99e0a6a9e4eee789b807891be6fd74/apps/payment_port/README.md).

## Prepare the buyer and the sealed language

Install Tcl 8.6, Tcllib and Python 3 with `cryptography`. The buyer's private
directory must be writable only by its operator. Provision `product.key` and
`payment.pub` as raw bytes as described in [licensed products](licensed-products.md).
Seal the source once with the product key and distribute the resulting ciphertext.
Preserve its bytes across renewals.

```sh
python3 backends/license/license.py seal seller/product.key \
  examples/bizkit-inventory/availability.tclmesh > buyer/inventory.sealed
tclsh examples/bizkit-inventory/on-prem.tcl buyer initialize
sha256sum buyer/inventory.sealed
```

The example initializes `buyer:inventory` under deployment `bizkit-onprem`.
The initialization prints the buyer language ID for the seller's invoice binding.
The read-only command checks the snapshot's merchant, item, unit and location
scope. Each invocation opens the encrypted language, compiles it with TclMesh's
safe compiler, and discards the in-memory manifest on exit.

## Bind Stripe invoices to the purchased terms

Use the seller's own Stripe account. The bridge uses authenticated, read-only
Stripe API calls pinned to `2025-03-31.basil`. Configure a Stripe snapshot
webhook for `invoice.paid` and `invoice.payment_succeeded`. The HTTP bridge
verifies the signature over the raw body and checks timestamp and account mode.
It uses the event only to locate an invoice. Offer terms are seller configuration.

For a test-mode pilot, put the seller's own test-mode invoice and customer IDs
into the offer file. The following listing shows a one-use initial offer. Replace
the artifact digest with the real SHA-256 and set the deadline to the
purchased UTC Unix expiration. Add one offer entry per invoice.

```json
{
  "livemode": false,
  "invoices": {
    "in_pilot1": {
      "customer": "cus_pilot",
      "deployment": "bizkit-onprem",
      "license_id": "inventory-availability",
      "language_id": "language:1",
      "holder": "buyer:inventory",
      "artifact_sha256": "0000000000000000000000000000000000000000000000000000000000000000",
      "amount_minor": 2400,
      "currency": "USD",
      "generation": 1,
      "expires_at": 1893456000,
      "use_limit": 1
    }
  }
}
```

The authoritative invoice must match the configured customer, currency and
amount. Its paid allocations must cover the full amount and have succeeded,
captured PaymentIntents. The bridge checks expanded charges for refunds and
disputes before issuing a receipt. Manual paid markings or credits alone
cannot issue a receipt. The SQLite outbox stores one immutable receipt per
invoice and per license generation. Duplicate deliveries, including distinct
Stripe events for the same invoice, return the existing issuance. A refund
that occurs after issuance does not revoke an imported receipt.

Keep the seller's Stripe API key, webhook secret and raw 32-byte Ed25519
signing seed in private files. Use a restricted Stripe key with read access to
the invoice, invoice payment and PaymentIntent/charge resources. Run the
loopback receiver behind a TLS endpoint that preserves the original body.
The same reconciler can fetch the invoice directly if the seller needs to
recover a missed webhook.

```sh
python3 backends/license/stripe_bridge.py serve \
  --offers seller/offers.json --outbox seller/outbox.sqlite \
  --stripe-key-file seller/stripe.key --signer-key-file seller/signer.seed \
  --webhook-secret-file seller/webhook.secret
```

For a new paid renewal, add a distinct invoice binding with the next generation,
a later deadline, and the new use allowance. Restart the bridge to load the
updated offers file. Verify or replay the new invoice through the same bridge.
For operator-initiated reconciliation, replace `serve` with `reconcile`,
omit the webhook secret option and pass the invoice ID as the final argument.

## Import and run on the buyer's host

Export the signed receipt and transfer that file to the buyer over the
approved file channel. The buyer imports each receipt in generation order
and before that receipt's deadline. An out-of-order receipt can be retried
after the previous generation is installed.
Verify the receipt inside the buyer's host through the TclMesh license API.

```sh
python3 backends/license/stripe_bridge.py export --outbox seller/outbox.sqlite in_pilot1 \
  > buyer/initial.receipt
tclsh examples/bizkit-inventory/on-prem.tcl buyer renew buyer/initial.receipt
tclsh examples/bizkit-inventory/on-prem.tcl buyer check check-1 \
  north-coop flour kg dock 7 examples/bizkit-inventory/stock.tcldict
```

The command prints `7`. An exact receipt replay acknowledges the payment without
adding a use. A spent or expired generation refuses new decryption. A later
verified generation allows a new request ID. The ledger keeps consumed request
IDs across generations. An issued receipt carries settlement evidence and
commercial terms. Scope checks on local inventory still run on the buyer.

## Replay the pilot

Run `python3 -B tests/test_stripe_license.py -v` with Tcllib installed. The
replay uses a loopback webhook and simulated Stripe API responses. It verifies
real HMAC signatures, verifies real Ed25519 receipts at the receiving TclMesh
entry point, and opens actual AES-GCM ciphertext in separate Tcl processes.
The tests cover payment replay, expiry, renewal, paid allocations over multiple
pages, and rejection of unverified charges.
