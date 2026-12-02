# Extended Global Lightfield Theory Lean Implementation Plan

> **For agentic workers:** Execute task-by-task with fresh Lean checks. Source workspace is the remote checkout `/private/code/global-LF/global-lightfield-theory-lean`; do not build on the Windows host.

**Goal:** Formalize the requested physical-space interfaces and the conditional analytic results for Lambertian normalization, block-contractive resolvents, nonlinear factorization, and bridge-error stability.

**Architecture:** Keep physical modeling contracts separate from algebraic/analytic theorems. Use product-measure L² Stokes fields, finite-dimensional Jones/Stokes maps, graph-form Maxwell data, measurable nonnegative BSDF kernels, and continuous receiver effects. Prove exact consequences only from explicit hypotheses and record which physical hypotheses remain external contracts.

**Tech Stack:** Lean 4.36.0, Mathlib v4.36.0, Lake 5.0.0.

**Spec:** `docs/superpowers/specs/2026-12-02-expanded-formalization-design.md`.

## Global Constraints

- Research source writes and reads are restricted to `/private/code/global-LF` on bi150.
- Use pinned `known_hosts`; do not use a connection-time key as its own trust evidence.
- Compute only on CPU cores 0–3; disable CUDA/HIP visibility; do not call any GPU.
- The local Windows Python executable is `D:\anaconda\envs\py311\python.exe`; use it only as the requested Paramiko client, never to run project code.
- If any interpreter launch reports `0xC0000022`, stop that path and do not retry; report exact command and exit code. Do not modify ACL, registry, security software, or global settings.
- Do not run pytest. Do not use a shared/fixed pytest basetemp.
- Only inspect the explicitly named public theory notes and project source. No recursive/full-repository file-name searches; no GT, array, sealed, or experiment-content reads.
- No experiments, renderer runs, real-material replay, independent-GT access, or GPU runs.
- Keep Lean 4.36.0 and Mathlib v4.36.0 pinned. No `sorry`, `admit`, or custom axiom.
- The Maxwell operator and Maxwell-to-ray discrepancy bounds remain explicit model inputs; do not claim universal physical validation.

---

### Task 1: Project state and analytic API audit

**Files:** Read only `lean-toolchain`, `lakefile.toml`, current `GlobalLightfieldTheory/*.lean`, the exact Mathlib files `Mathlib/Analysis/SpecificLimits/Normed.lean`, `Mathlib/MeasureTheory/Function/LpSpace/Basic.lean`, and `Mathlib/MeasureTheory/Measure/Lebesgue/VolumeOfBalls.lean`.

- [x] Confirm remote branch is based on the pushed public `main` commit and the only working directory is `/private/code/global-LF/global-lightfield-theory-lean`.
- [x] Record exact Mathlib theorem names for the normed geometric series and unit-ball volume.
- [x] Check that no project build process is already active before starting another.

### Task 2: Physical carrier and polarization model

**Files:**
- Create: `GlobalLightfieldTheory/Physical/Spaces.lean`
- Create: `GlobalLightfieldTheory/Physical/Polarization.lean`
- Create: `GlobalLightfieldTheory/Tests/PhysicalFieldsTest.lean`
- Modify: `GlobalLightfieldTheory.lean`

**Interfaces:**
- `StokesVector := Fin 4 → ℝ` and `stokesAdmissible s := 0 ≤ s 0 ∧ s 1 ^ 2 + s 2 ^ 2 + s 3 ^ 2 ≤ s 0 ^ 2`.
- `PositionDirection Ω S := Ω × S`, with explicit product measure `μΩ.prod μS`.
- `LightField Ω S μΩ μS := MeasureTheory.Lp StokesVector 2 (μΩ.prod μS)`.
- `JonesCartesian := Fin 4 → ℝ`, interpreted as `(Re Ex, Im Ex, Re Ey, Im Ey)`; `jonesToStokes` returns intensity and Q/U/V coordinates.
- `jonesToStokes_admissible` proves the Stokes cone by polynomial normalization.
- `MuellerChannel` contains a real 4×4 matrix and an explicit cone-preservation proof.

- [x] Write compile examples for L² carrier instantiation and finite-dimensional Jones/Stokes values.
- [x] Verify the Stokes cone test fails when a purported Jones identity is absent.
- [x] Implement the Jones-to-Stokes map and prove its admissibility theorem without axioms.
- [x] Run only the affected Lake test targets on the server with CPU affinity 0–3.

### Task 3: Maxwell, BSDF, and receiver contracts

**Files:**
- Create: `GlobalLightfieldTheory/Physical/Maxwell.lean`
- Create: `GlobalLightfieldTheory/Physical/BSDF.lean`
- Create: `GlobalLightfieldTheory/Physical/Receiver.lean`
- Create: `GlobalLightfieldTheory/Tests/PhysicalModelTest.lean`
- Modify: `GlobalLightfieldTheory.lean`

**Interfaces:**
- Complex vector fields use `Fin 3 → ℂ`; Maxwell fields and curl outputs are L² objects on the supplied measured position domain.
- `MaxwellGraphState` stores E, H, curl-E and curl-H values so the differential-domain obligation is explicit.
- `FrequencyDomainMaxwell` contains positive frequency, constitutive continuous-linear maps ε and μ, source J, and the two equations `curl E = iω μ H`, `curl H = J - iω ε E`; divergence/boundary requirements are named predicates, never silently assumed.
- `BSDFKernel` has nonnegative measurable reflection and transmission kernels. Energy conservation is an explicit integral inequality over the caller-supplied cosine-weighted directional measure.
- `Receiver` contains bounded linear maps for loaded measurements and the unloaded target, plus explicit configuration labels and a target effect.

- [x] Write interface type-instantiation fixtures and a nonzero exact homogeneous Maxwell solution. The finite angular-measure material fixture is supplied by the Lambertian BSDF instance.
- [x] Implement the structures using only the listed files and stable Mathlib APIs.
- [x] Add tests that check typed source/material/boundary/receiver fields are present.
- [x] Run the affected Lake test targets on CPU 0–3.

### Task 4: Lambertian normalization from projected disk measure

**Files:**
- Create: `GlobalLightfieldTheory/Physical/Lambertian.lean`
- Create: `GlobalLightfieldTheory/Tests/LambertianTest.lean`
- Modify: `GlobalLightfieldTheory.lean`

**Interfaces:**
- Use `EuclideanSpace ℝ (Fin 2)` and its Lebesgue measure; projected cosine hemisphere is the open unit disk.
- Prove the disk/cosine-measure mass equals `Real.pi` using Mathlib’s `EuclideanSpace.volume_ball` in dimension two.
- Define constant BRDF `fρ = ρ / Real.pi` for nonnegative reflectance.
- Prove its cosine-weighted integral equals ρ and prove uniqueness among constant kernels when the measured outgoing reflectance equals ρ.

- [x] Write the theorem examples first and compile them to confirm the expected failures are about missing declarations.
- [x] Implement the volume and constant-integral proofs using the pinned Mathlib declarations.
- [x] Prove the uniqueness statement by nonzero-π field algebra.
- [x] Run the Lambertian test target on CPU 0–3.

### Task 5: Infinite-dimensional block-contractive resolvent

**Files:**
- Modify: `GlobalLightfieldTheory/Resolvent.lean`
- Create: `GlobalLightfieldTheory/Tests/ResolventBlockTest.lean`

**Interfaces:**
- State over `X →L[ℝ] X` (or `X →L[ℂ] X`) with `[NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]`.
- Given `r > 0`, `0 ≤ q < 1`, and `‖K ^ r‖ ≤ q`, define `S := ∑ j ∈ range r, K ^ j` and `T := ∑' m, (K ^ r) ^ m`.
- Define block resolvent `R := S * T` and prove `(1-K)*R = 1`, uniqueness of solutions to `(1-K)u=s`, `u=R s`, and `‖R‖ ≤ (∑ j ∈ range r, ‖K^j‖)/(1-q)`.
- The path-series representation is block-grouped by event count modulo r; the proof documents that grouping explicitly.

- [ ] Write examples/tests for `r=1` contraction and the degenerate identity operator as a counterexample when q<1 is missing.
- [x] Prove geometric summability from `‖K^r‖<1` via Mathlib `Analysis.SpecificLimits.Normed`.
- [x] Prove the finite polynomial identity in a noncommutative ring; retain the existing commutative finite theorem where useful.
- [x] Prove solution uniqueness by applying the r-step norm bound to any null solution.
- [x] Build the complete root library and affected tests on CPU 0–3.

### Task 6: Nonlinear factorization and quantitative recovery / bridge error

**Files:**
- Create: `GlobalLightfieldTheory/Identifiability/Nonlinear.lean`
- Create: `GlobalLightfieldTheory/Identifiability/Stability.lean`
- Create: `GlobalLightfieldTheory/Tests/NonlinearIdentifiabilityTest.lean`
- Modify: `GlobalLightfieldTheory.lean`

**Interfaces:**
- For arbitrary `F : Θ → Y`, `P : Θ → Z`, and `[Inhabited Z]`, prove target constancy on all fibers of F iff a decoder `D : Y → Z` satisfies `P = D ∘ F`.
- Define a target modulus hypothesis `dist (F x) (F y) ≤ ε → dist (P x) (P y) ≤ ω ε`.
- Prove the bridge estimate from candidate residual ρ, data noise δ, forward bridge ηF, target bridge ηP: `dist (Papprox xhat) (P x*) ≤ ηP + ω (ηF + ρ + δ)`.
- Derive the Lipschitz specialization `ηP + (ηF+ρ+δ)/γ` under `ω t ≤ t/γ`.

- [x] Add failing API-level examples for the factorization iff and error-bound composition.
- [x] Implement the decoder via a choice from the observed fiber and a default outside `range F`.
- [x] Implement the stability proof by chaining metric triangle inequalities; show each error term appears exactly once.
- [x] Map theorem names to UT10–UT13 in the formalization map.
- [x] Run all affected tests on CPU 0–3.

### Task 7: Scope audit, complete build, and publication

**Files:**
- Modify: `README.md`
- Modify: `SCOPE_AND_LIMITATIONS.md`
- Modify: `FORMALIZATION_MAP.md`
- Modify: `CHANGELOG.md`

- [x] Mark which assumptions are mathematical hypotheses and which require future physical evidence.
- [x] Scan project source for `sorry`, `admit`, custom `axiom`, credential strings, generated build output, and unexpected untracked files.
- [x] Run full `lake build` under CPU affinity 0–3 and record exit status.
- [x] Review diff and commit on `formalization-expansion`.
- [ ] Publish through the existing repository authentication path after verifying the exact GitHub tree/commit.

## Implementation audit (2026-12-03)

The implementation additionally contains a canonical angular measure (4π), an exact nonzero homogeneous Maxwell solution, an integral aperture receiver, a global nonlinear inverse example, an infinite-dimensional finite-data obstruction, a Neumann truncation remainder and coherent-intensity bridge bounds. All are included in the default build and critical axiom audit. The originally planned dedicated identity-operator fixture was not added; no passing result for that fixture is claimed. The general-scene physical/empirical obligations remain open as documented in the completion audit.
