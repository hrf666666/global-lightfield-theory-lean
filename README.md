# Global Lightfield Theory Lean

Lean 4 formalization of mathematical models and conditional recovery theorems for the Global Lightfield Theory.

## Checked mathematical content

- Position × unit-direction geometry, a canonical solid-angle measure of total mass 4π, measured L² Stokes fields, the Stokes cone, Jones-to-Stokes admissibility, and cone-preserving Mueller maps.
- Classical three-dimensional frequency-domain Maxwell equations with coordinate Fréchet derivatives, constitutive tensors, divergence equations and explicit boundary predicates; a nonzero exact homogeneous-vacuum plane-wave instance.
- L² Maxwell graph-domain contracts, measurable passive reflection/transmission kernels, a concrete Lambertian BSDF, finite-aperture Riesz receivers, and quadratic coherent pixels.
- A Banach-ring block resolvent from `‖K^r‖ < 1`, both inverse identities, its norm bound, summability of the ordinary Neumann series, an exact truncation remainder, and existence/uniqueness on complete normed state spaces.
- An explicitly instantiated L² uniform-loss transport whose contraction gap is proved from its definition.
- Exact nonlinear fiber factorization iff a decoder exists, decoder stability on the observed range, a nonlinear globally stable inverse example, UT12/UT13 recovery budgets, and equation-residual-to-field/receiver error estimates (including quadratic coherent intensity).
- Lambertian `ρ/π` normalization and uniqueness, including a proved equality of the canonical sphere cosine-projection measure and disk area. This connects the previously separate disk-area and polar-integral calculations to the actual S² measure.

- Material-derived Maxwell energy identities with electric/magnetic loss weights, retained boundary-defect budgets, actual Fourier Green cancellation, a constructed full untruncated Z³ L² solver, uniqueness, source-linked Gauss constraints, and a lossless resonance obstruction.
- An ideal depolarizing Lambertian Mueller kernel on the canonical sphere, with cone preservation, integrable illumination, flux/passivity and scalar-BSDF reduction. Its full angular L² scattering operator has exact norm |ρ| and, for 0≤ρ<1, a two-sided resolvent, ordinary Neumann convergence and unique transport solution.
- Actual homogeneous complex-WKB classical curl residual identities, attenuation and finite-energy spatial field error estimates; a high-frequency rate retains uniform-loss, amplitude-derivative and boundary obligations.
- The actual nonlinear homogeneous coefficient-to-mode Maxwell map, global identifiability on its nonzero-E/H class, an explicit rational coefficient decoder and a derived Lipschitz constant on bounded, sufficiently excited observed ranges.

These are mathematical models and conditional theorems. General physical Maxwell-to-ray convergence, material/boundary stability constants, receiver calibration, and empirical validation are separate obligations. See [SCOPE_AND_LIMITATIONS.md](SCOPE_AND_LIMITATIONS.md).

## Reproducible build

Pinned versions: **Lean 4.36.0**, **Mathlib v4.36.0** (commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`).

```sh
lake exe cache get
lake build
```

The default build includes the root library, theorem examples and the axiom audit. The axiom audit prints the Lean axiom dependencies of the central theorems. Classical choice, propositional extensionality and quotient soundness are part of the standard Lean foundations; no project-specific axiom is intended.

For a Linux CPU-limited build:

```sh
CUDA_VISIBLE_DEVICES="" HIP_VISIBLE_DEVICES="" taskset -c 0-3 lake build
```

All verification for the expanded theory is performed on the authorized CPU server. No Windows Lean build is required.

## Mathematical assumptions

Theorems expose their assumptions. General interfaces retain a measured domain, gap, graph/boundary contract or inverse modulus. The selected material models derive their gaps and inverse constants from actual reflectivity or constitutive-loss hypotheses; the complex-WKB class computes its residual from classical curls. None certifies arbitrary real materials or scenes. See [the Maxwell contract](docs/MAXWELL_ENERGY_AND_WKB.md).

A decoder is guaranteed on the observation range. Its arbitrary default outside that range is not asserted to be continuous; noisy reconstruction is handled by the separate candidate-residual recovery theorem.

The detailed theorem map is in [FORMALIZATION_MAP.md](FORMALIZATION_MAP.md). The completion audit and external inputs still needed for a general physical certificate are in [docs/COMPLETION_AUDIT.md](docs/COMPLETION_AUDIT.md).

## Source theory

The mathematical source is the Global-LF research note “非朗伯全域光场统一理论定理” (2026-11-14), especially UT1–UT15, together with the synthesis and gate-matrix notes dated 2026-11-13. The formalization map records the correspondence and limitations rather than treating the original prose as a proof.

## License

MIT. See [LICENSE](LICENSE).