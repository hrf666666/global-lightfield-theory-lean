# Expanded Global Lightfield Theory Formalization Design

Date: 2026-12-02

## Objective

Extend the pinned Lean 4.36.0 / Mathlib v4.36.0 repository with a substantially more concrete mathematical model for light fields, polarization, Maxwell fields, BSDF transport, and receivers, together with machine-checked conditional theorems for block-contractive transport, nonlinear identifiability, stable approximate recovery, and Lambertian normalization.

## Interpretation and theorem boundary

“Concrete Maxwell model” means the data types, domains, weak/graph-domain differential outputs, constitutive maps, source, frequency-domain equations, and measurement maps are represented in Lean. The PDE operators are explicit inputs to the model; the library will not claim that an arbitrary user-supplied operator is the distributional curl on a particular physical geometry.

“Maxwell-to-geometric-optics error bound” means the source UT12/UT13 stability estimate is proved from a bridge contract that supplies numerical or analytic forward and target discrepancy bounds. Lean proves propagation of those bounds. It does not derive a universal Maxwell-to-ray error estimate for arbitrary materials or scenes.

“Spectral gap” means an explicit uniform block contraction `‖K^r‖ ≤ q < 1` on a complete normed state space. The formal theorem derives a block Neumann inverse, a resolvent norm bound, existence, and uniqueness. It does not assert that every physical scene satisfies the contraction hypothesis.

“Lambertian law” is derived as the unique constant BRDF whose cosine-weighted hemispherical integral equals reflectance. The projected cosine measure is represented by the unit disk and its area is proved to be π using Mathlib’s Euclidean-ball volume theorem.

No experiments, renderer runs, GT access, or GPU work belong to this theory task.

## Architecture

1. `Physical/Spaces.lean` defines position-direction domains, a Stokes-vector cone, and L² light-field carriers using an explicit product measure.
2. `Physical/Polarization.lean` defines Cartesian Jones amplitudes, their Stokes map, the Stokes cone invariant, and cone-preserving Mueller channels.
3. `Physical/Maxwell.lean` defines frequency-domain Maxwell graph data with electric/magnetic fields, curl outputs, constitutive maps, source, and equations in L².
4. `Physical/BSDF.lean` defines measurable nonnegative directional reflection/transmission kernels and an energy contract.
5. `Physical/Receiver.lean` defines bounded measurement and target effects, including loaded/unloaded configuration labels.
6. `Physical/Lambertian.lean` constructs the cosine-projected disk measure, proves its mass is π, proves `ρ/π` normalizes to ρ, and proves uniqueness among constant kernels.
7. `Resolvent.lean` proves the block-contractive theorem for continuous linear operators on a complete normed state space, with constants exposed in the theorem statement.
8. `Identifiability/Nonlinear.lean` proves decoder factorization iff target constancy on observation fibers for arbitrary functions, with a nonempty/default target contract.
9. `Identifiability/Stability.lean` proves an abstract modulus-of-continuity recovery inequality and instantiates the UT12/UT13 bridge/candidate-residual/data-noise decomposition.
10. Scope, formalization map, and README are updated to distinguish checked mathematical consequences from physical contracts.

## Acceptance criteria

- Every new theorem compiles under the exact pinned toolchain and dependency revision.
- No `sorry`, `admit`, custom axiom, or hidden theorem assumption is introduced.
- The contraction assumption, Maxwell differential operators, constitutive coefficients, receiver maps, and Maxwell-to-ray bridge discrepancies are visible in types and theorem arguments.
- The disk-volume proof, not a bare postulate, supplies the `π` normalization used by the Lambertian theorem.
- Nonlinear fiber factorization is an iff theorem; approximate recovery is a named quantitative inequality with every error term represented.
- Build and tests execute only on bi150, CPU 0–3, with no GPU use.
- No GT, sealed material, or experiment files are read.
- The final commit is pushed to the existing public repository only after successful full build and diff review.
