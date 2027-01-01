# TclMesh

TclMesh is a TCL reference kernel for building hash-bound application semantics with capability-scoped languages, canonical actions, fivefold deontic judgments, idempotent effects, and private-computation circuit IR.

**Current release target:** v0.2.0 reference kernel.

TCL may be highly dynamic while defining meaning; authoritative execution is reduced to typed, canonical, versioned, hash-bound, capability-bounded manifest data.

## What v0.2.0 ships

- immutable, versioned manifest installation;
- schema-aware canonical manifest hashing;
- explicit hash-bound activation;
- canonical action operations rather than mutable runtime callbacks;
- transaction-guarded state transitions;
- active-language and holder-bound capability enforcement;
- attenuating user/agent language delegation;
- W/N/M/K/H deontic resolution with explicit conflicts;
- idempotent effect proposal, authorization, and execution lifecycle;
- private-computation circuit IR construction and validation;
- safe, resource-limited compiler and hygienic `gensym`;
- numeric comparison, membership, containment, and boolean predicates;
- pluggable persistent registries and single-process atomic file storage;
- durable manifest-pinned workflows with idempotency-gated retry and reconciliation;
- append-only structured audit stream;
- macro registry/expansion primitives;
- executable end-to-end example and acceptance tests.

v0.2.0 does **not** claim FULL v1 conformance. Ceremony execution, process supervision, and cryptographic private-computation execution remain on the roadmap.

## Unreleased v0.3 work on main

The private reference runtime now provides backend profiles, opaque handles,
differential evaluation, and reference/authorization-quorum state with actual process-restart
recovery. `private digest` identifies a canonical circuit;
`private evaluate-bound` resolves an installed circuit from the active manifest
and carries its version/hash and output provenance into release requests.

Manifest-declared `authorization-quorum` policies enforce holder/language roles,
context, revocation, and current manifest authority. These approvals are not
cryptographic decryption shares. `threshold-release` policies fail closed: no
cryptographic threshold backend is integrated. The TFHE process retains a complete
client key and offers only explicitly named single-key authorization release.
See [the threshold boundary and KMS compatibility investigation](docs/threshold-release-boundary.md).
The [P2b adversarial research tests](docs/threshold-q45-p2b-adversarial-acceptance.md)
preserve the 640-case toy replay and demonstrate accepted dishonest partials
that flip its result. They characterize missing protocol checks and do not
establish malicious-secure threshold FHE.
Its [Lean and Quint verification layer](docs/threshold-q45-formal-verification.md)
checks the abstract admission boundary and finite ceremony models, including
counterexamples and a generated trace replay against the actual toy actor.
The [Lean and Quint testbanks](formal/testbanks/README.md) organize 78 acceptance
cases for execution on the operator's server, with a manual self-hosted workflow
and per-case receipts. The new banks await server execution.
Range certificates make encrypted integer arithmetic exact by proof: under an
`int<W>-checked` profile a circuit is evaluated only if interval arithmetic from
its declared input ranges keeps every intermediate inside the `W`-bit word, and
the Lean checker is proved sound for that (`spec/TclMesh/Range.lean`), so
wrapping (TFHE `FheInt32` or `FheInt64`) can never occur. The arithmetic is the
`finite_exact/word_range` contract of larsbx/finite-math-kernels (`UPSTREAM.toml`).

This remains trusted-adapter plumbing: identity authentication, keyset/share
verification, type enforcement, choosing the CRS ceremony's contributors
(a multi-party `tclmesh-tfhe-crs` ceremony is verified at `publish`, and its
trapdoor is unknown unless every contributor colludes; ciphertext ranges can be
proved in zero knowledge with `tclmesh private import`, exact bounds clamped
there or admitted by a released bit with `range-check` and `admit`, or
enforced by clamping with `tclmesh range guard`),
and cryptographic
confidentiality remain application/backend obligations. The bundled backend executes plaintext. See the [roadmap](docs/roadmap.md)
and [security boundaries](SECURITY.md) before integrating it.

## Licensed product decryption

The optional licensed-product backend opens encrypted deliverables under
payment-backed, holder-scoped licenses. It spends use slots durably and checks
deadlines at decryption. See [licensed products](docs/licensed-products.md).

## Install

Requirements:

- TCL 8.6 or newer;
- Tcllib `sha256`.

Add the repository root to `auto_path`:

```tcl
lappend auto_path /path/to/tclmesh
package require tclmesh 0.2.0
```

## Run the example

```text
tclsh examples/shipment.tcl
```

Expected output:

```text
accepted|N|succeeded|private-ir-ok
```

The example demonstrates:

1. canonical manifest definition;
2. immutable installation and hash-bound activation;
3. a holder-bound language instance;
4. guarded action execution;
5. fivefold deontic resolution;
6. effect proposal and idempotent execution;
7. private-circuit IR validation.

## Test

```text
tclsh tests/all.tcl
```

The top-level test runner propagates failures to the process exit status. CI also injects an intentional failing test to verify that invariant.

## Core boundaries

TclMesh preserves six boundaries:

1. TCL syntax vs. canonical semantics.
2. Decision vs. external effect.
3. Deontic judgment vs. authorization/execution.
4. Language vocabulary vs. underlying authority.
5. Private-computation IR vs. plaintext release.
6. Extensible declaration logic vs. a small authoritative runtime.

## Documentation

- [Quickstart](docs/quickstart.md)
- [Architecture](docs/architecture.md)
- [Tier A kernel and conformance](docs/kernel.md)
- [Proofs (Lean 4)](docs/proofs.md)
- [Normative v1 target](docs/spec-v1.md)
- [Roadmap and release scope](docs/roadmap.md)
- [Security](SECURITY.md)
- [Changelog](CHANGELOG.md)

## Release status

v0.2.0 is suitable as a **reference-kernel/source release** and for controlled integrations that provide appropriate durable storage and trusted adapters.

The in-memory registries are intentionally reference implementations. Applications requiring crash durability, multi-process authority, or distributed consistency must supply durable deployment boundaries before treating those registries as production authorities.

## License

Licensed under the [Apache License, Version 2.0](LICENSE).
