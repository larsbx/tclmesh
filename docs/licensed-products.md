# Licensed product decryption

A TclMesh language can hold a capability to decrypt a seller's encrypted language
package or other deliverable. Every decryption uses one slot in the current paid
generation. The deadline and the remaining slots both apply. Descendants of the
licensed language share the same slots and deadline. A one-shot grant has
`use_limit = 1`. A paid release can offer encrypted source and a compiled binary
under one signed manifest. Either format spends a slot from the same grant.

## Deployment and packaging

The optional backend requires Python 3, SQLite from its standard library, and
the Python `cryptography` package. Deploy it behind a trusted TclMesh adapter
that authenticates the caller, provisions language instances, and holds the
product key. The adapter should pass decrypted language source to its approved
compiler inside the trust boundary. A consumer given plaintext can keep a copy.
For an air-gapped deployment, import signed receipts and run the adapter with
trusted time and a ledger protected against restoration to an older version.

Seal a product with the raw AES key using
`python3 backends/license/license.py seal product.key product.tcl > product.sealed`.
The format is a 12-byte random nonce followed by AES-GCM ciphertext and tag,
with the associated data `tclmesh.product.v1`. Use a dedicated product key and
keep it inside the trusted deployment. The receipt binds the SHA-256 digest
of each entire sealed file. These keys and rights are for the seller's product.
Customer data and its release permissions stay under the customer's authority.

Start the trusted adapter with an independently provisioned raw 32-byte Ed25519
payment public key and the raw product key. All workers handling one deployment
identity must share the same authoritative local SQLite ledger. Persist the
language registry too, and reopen it before serving requests.

```tcl
tclmesh license configure $database $deployment $paymentPublicKeyPath $productKeyPath
set language [tclmesh language instantiate Product $customer {decrypt:report} {decrypt:report}]
tclmesh license renew $receiptBytes $signatureBytes
set source [tclmesh license decrypt report $language $authenticatedActor $requestId $sealedBytes]
```

Instantiate the language once and retain its ID. Open files in binary mode.
The application chooses stable request IDs and preserves them across retries.
The TclMesh adapter checks the authenticated holder, the exact command and
capability, and the active ancestor chain on each request.

## Payment evidence and renewal

The trusted reconciliation service verifies full settlement under the invoice
terms before signing. TclMesh verifies that service's Ed25519 signature.
Processor events and bank records enter through the reconciliation service.
A signed receipt is canonical JSON with the following fields. For Stripe, see the
[seller bridge and BizKit on-prem pilot](stripe-bizkit-pilot.md).

| Fields | Meaning |
| --- | --- |
| `type`, `status` | Literal `tclmesh.payment.v1` and `settled` |
| `deployment`, `license_id`, `language_id`, `holder`, `artifact_sha256` | Permanent scope of a license |
| `payment_id`, `amount_minor`, `currency` | Unique settlement ID, positive amount in minor units, three-letter uppercase currency |
| `generation`, `expires_at`, `use_limit` | Positive integers for the paid generation, exclusive UTC Unix deadline and granted number of uses |

For two formats, issue `tclmesh.payment.v2`. This signed receipt also serves as
the release manifest for the paid generation. Replace `artifact_sha256` with
`artifacts`, an object containing exactly `source` and `binary`. Each value is
a distinct lowercase SHA-256 digest of the corresponding sealed file. The
deadline, use budget and request history apply across both files. Both hashes
and the receipt version must match on renewal. Existing single-file grants and
receipts continue to use v1.

For a v2 grant, supply `source` or `binary` after the sealed bytes when calling
`tclmesh license decrypt`. The service checks the ciphertext against the signed
hash for that format before spending a slot. Request IDs are unique per license
across formats and generations. Compile or interpret decrypted bytes only
inside the trusted adapter. The license gate charges decryption attempts.

The signature covers the exact ASCII bytes with keys sorted at every level,
separators `,` and `:`, and no trailing newline. The signature argument is the 64 raw
bytes. Start at generation one. A distinct verified payment can advance the
generation by one, extend the deadline, and replace the use budget. Replaying
the exact receipt acknowledges the prior settlement without refilling any
budget. Reusing a payment ID with a different receipt is refused. Keep payment
IDs unique across connected settlement sources in the deployment.

## When a use is spent

The ledger commits the request ID and spends the slot before AES-GCM runs. A
failed or interrupted decrypt spends the slot. A retry using the same ID
cannot decrypt again, including after renewal or restart. Before returning
plaintext the adapter also checks that the original generation is current and
the deadline is still in the future. A stored time watermark refuses clock
rollback. An expired access request still records the observed time.

Lean proves the lifecycle over an abstract durable ledger and authenticated
scope and payment predicates. Quint replays use, expiry, rollback, crash and
renewal. The integration suite drives real ciphertext, signatures and SQLite
through the Tcl entry point and tests concurrent claims separately.

## School assessment grants

A trusted school host may issue a separately signed `tclmesh.assessment.v1`
grant. The canonical JSON contains exactly `type`, `deployment`,
`license_id`, `language_id`, `holder`, `artifact_sha256` and `expires_at`.
The installed grant carries one use, an exclusive UTC deadline, and no
renewal. Its exact replay acknowledges issuance without replenishing a use.
Payment receipts and assessment grants use separate issuance and decrypt
commands. Configure an independent school verification key and deployment.

The trusted license driver accepts `issue-assessment` with the same stdin
framing as `renew`, and `decrypt-assessment` with the single-artifact
`decrypt` framing. Authenticate the live holder before invoking the driver.
The school host decides which staff can issue a grant and how a live
assessment session closes. The driver binds and consumes the encrypted form.
