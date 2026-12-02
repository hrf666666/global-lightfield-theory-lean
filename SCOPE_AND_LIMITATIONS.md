# Scope and limitations

## Concrete models

`Physical/Spaces.lean` defines a real three-dimensional unit-direction sphere and L² Stokes fields over an explicit position-direction product measure. Its four-component Stokes fibers use the finite product norm; this gives a concrete Banach L² model. `Physical/CanonicalField.lean` constructs the canonical solid-angle measure from three-dimensional Euclidean volume, proves its mass is 4π, and defines the concrete Ω×S² scene field using restricted spatial volume. No unbounded point-evaluation functional is introduced on L² equivalence classes.

`Physical/Polarization.lean` derives the fully polarized Stokes identity from four real Jones components and proves cone admissibility. Mueller channels are actual four-dimensional linear maps with cone preservation required in their types.

`Physical/Maxwell.lean` gives both L² curl graph-domain contracts and explicit coordinate formulas for the classical three-dimensional curl and divergence. The `ClassicalMaxwellProblem.IsSolution` predicate requires differentiability of E, H and the constitutive fields; this prevents the total `fderiv` operation from being mistaken for a physical derivative outside its domain. Constitutive coefficients, sources, domain and boundary predicates are explicit inputs.

`Physical/PlaneWave.lean` instantiates the classical Maxwell model with a nonzero, exact, transverse plane wave in homogeneous vacuum units ε=μ=1 and time convention exp(-iωt). This is an interior solution. It does not establish interface, cavity, loaded-detector or arbitrary-scene boundary conditions. The equivalence between a particular distributional H(curl) realization and the abstract L² graph relation still requires a separate domain theorem.

`Physical/BSDF.lean` specifies measurable nonnegative reflection/transmission kernels and a separate integral passivity obligation. `Physical/LambertianBSDF.lean` fills that interface using the proved ρ/π law. `Physical/Receiver.lean` supplies bounded measurement/target maps, an L² finite-aperture Riesz receiver and a nonnegative quadratic coherent-pixel response. Physical detector calibration is not inferred.

## Infinite-dimensional transport

`Analysis/Resolvent.lean` proves the left/right inverse and norm bound for the block resolvent under the explicit gap `‖K^r‖ ≤ q < 1`. It proves ordinary event-order Neumann summability and its equality to the block resolvent for `r>0` in a complete normed ring with norm-one identity. No finite-dimensional restriction is imposed. Existence and uniqueness of the transport solution are proved on a complete normed state space.

`Physical/Attenuation.lean` provides a concrete uniform-loss L² instance and proves its gap. For a general passive transport T followed by a loss factor q, the condition `‖T‖ ≤ 1` is exposed. Row passivity of a BSDF alone is not asserted to imply L² contraction; an appropriate Schur or measure-invariance argument remains necessary for a particular scene.

## Nonlinear recovery and bridges

`Identifiability/Nonlinear.lean` proves decoder existence iff the target is constant on full observation fibers. A first-order Jacobian kernel condition is not substituted for this global condition. `finite_data_no_full_decoder` proves that finite linear observations cannot decode the full state on an infinite-dimensional parameter space; a physical target/parameter restriction is therefore substantive. A chosen decoder is stable on the observation range when a global target stability bound holds. Its value outside that range is arbitrary.

`Identifiability/Example.lean` proves a nonlinear global stability example for F(x)=x+x³ with target x. It is a mathematical example, not a material experiment.

`Identifiability/Stability.lean` proves UT12/UT13 by accounting once for each forward discrepancy, target discrepancy, candidate residual and data error. The inverse modulus is an explicit hypothesis.

`Analysis/Bridge.lean` derives field error from a residual in the exact equation plus a stable-inverse estimate, then transfers that error through a bounded receiver. `Analysis/IntensityBridge.lean` also proves the quadratic intensity bound with its required amplitude factor and a counterexample to additive coherent intensity. It derives a high-frequency convergence rate from a uniform stability bound and a residual rate. This strengthens a bare output-discrepancy contract but does not prove such estimates for arbitrary Maxwell media, interfaces, caustics or receivers. Applying it to Maxwell requires an actual normed graph domain and a justified operator realization.

## Lambertian law

The law f_r=ρ/π is proved as the unique constant BRDF with hemispherical reflectance ρ. The normalization is proved in two ways: the projected unit disk has area π, and the polar integral of cos θ sin θ over the hemisphere equals π. Constancy/isotropy and energy reflectance define the Lambertian material class; the theorem does not claim that every real material has a constant BRDF. The sphere-to-disk bridge is now proved, rather than assumed: `HemisphereProjection.lean` establishes equality between canonical cosine-weighted solid angle pushed through orthographic projection and the unit-disk area measure. The proof uses a bijective upper-hemisphere graph, the derived three-dimensional cone Jacobian r²/z, an actual Euclidean-volume-preserving coordinate split, and the radial moment 1/3. `lambertian_canonical_sphere` therefore proves normalization directly on the canonical S² measure. The equatorial contribution has zero cosine weight; the graph itself uses the open upper hemisphere.

## Empirical and physical obligations

No real-material replay, renderer run, GPU computation, sealed-data read, or independent-ground-truth validation has been performed in this theory extension. No paths to an authorized real-material/independent-GT validation set were supplied for this task. Such validation requires a declared source/geometry/material/receiver contract, exact authorized data paths, provenance and full SHA-256 binding, plus a protocol addressing prior blindness incidents. See `docs/VALIDATION_INPUTS.md`.

The general physical goal remains open while those assumptions and validation obligations are unproved. A successful Lean build verifies the represented deductions; it does not by itself certify a real-world scene.