# Global Lightfield Theory Lean

A Lean 4 formalization of selected abstract and algebraic claims from the Global Lightfield Theory. The project makes its assumptions visible and keeps theorem scope close to the mathematics represented in Lean.

## Current scope

This project formalizes typed interfaces for a field, transport model, BSDF and observation; embeds a constant Lambertian response into an abstract BSDF interface; proves a finite geometric identity for a nilpotent event operator; and proves linear kernel criteria for first order target invariance and added observation channels. A concrete two-coordinate example shows that detecting one dark direction does not establish full target identifiability.

The formalization does not establish a Maxwell-to-ray bridge, convergence for an infinite-dimensional transport operator, real-material accuracy, recovery from a universal finite set of views, or validation against independent ground truth. See [SCOPE_AND_LIMITATIONS.md](SCOPE_AND_LIMITATIONS.md) and [FORMALIZATION_MAP.md](FORMALIZATION_MAP.md).

## Build

Requirements are pinned to Lean 4.36.0 and Mathlib 4.36.0.

```sh
lake exe cache get
lake build
```

The cache command is an optional speed-up. A clean environment can instead let Lake fetch dependencies and build them. For the server verification in this project, Lake ran under a four-core CPU affinity limit. Lake itself does not expose a `-j` flag in this version.

## Project layout

- `GlobalLightfieldTheory/Basic.lean`: abstract field, target and observation carriers.
- `GlobalLightfieldTheory/Transport.lean`: typed transport-model interface.
- `GlobalLightfieldTheory/Lambertian.lean`: constant-response special case of a general BSDF interface.
- `GlobalLightfieldTheory/Resolvent.lean`: finite geometric and nilpotent inverse identities.
- `GlobalLightfieldTheory/Identifiability.lean`: kernels, same-fiber invariance and factorization interfaces.
- `GlobalLightfieldTheory/Channels.lean`: paired channels, partial gain, and a counterexample to full identifiability.
- `GlobalLightfieldTheory/Scope.lean`: explicit statements of unformalized validation obligations.
- `GlobalLightfieldTheory/Tests/`: compile-time examples for the library claims.

## Source theory

The mathematical source is the Global-LF research note “非朗伯全域光场统一理论定理” (2026-11-14), especially UT2–UT15, together with the synthesis and gate-matrix notes dated 2026-11-13. The formalization map records what each Lean theorem covers and where it narrows or leaves the source claim conditional.

## License

MIT. See [LICENSE](LICENSE).

