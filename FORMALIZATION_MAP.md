# Formalization map

The source is the Global-LF unified theorem note dated 2026-11-14 and its linked theory notes.

| Source claim / request | Lean module or declaration | Exact coverage | Remaining obligation |
|---|---|---|---|
| UT1 position-direction space | `Physical.Spaces`, `FullLightField` | Unit sphere in real three-space; measured L² Stokes fields | The particular spatial/angular measure and scene contract |
| Canonical angular measure | `canonicalSolidAngle_mass`, `SceneLightField` | Euclidean-volume induced solid angle, mass 4π, concrete Ω×S² L² model | Represented Euclidean geometry is proved; particular scene geometry remains input |
| Polarization | `jonesToStokes_pure`, `jonesToStokes_admissible`, `MuellerChannel` | Jones/Stokes algebra and cone-preserving maps | Material-specific Mueller coefficients |
| Maxwell equations | `MaxwellProblem`, `ClassicalMaxwellProblem.IsSolution` | Curl graph contract; explicit coordinate curl/divergence and constitutive equations | Weak-domain correspondence, boundary well-posedness |
| Concrete Maxwell instance | `vacuum_plane_wave_solution`, `vacuumElectric_nonzero` | Nonzero exact homogeneous interior plane wave | Interfaces, actual receiver loading, arbitrary material/geometry |
| Unified BSDF | `BSDFKernel`, `lambertianKernel` | Measurable nonnegative kernels, integral passivity, concrete normalized Lambertian instance | Other material kernels and their actual energy contracts |
| Receiver model | `Receiver`, `apertureReceiver`, `CoherentPixel` | Bounded loaded/unloaded maps, finite-aperture L² functional, quadratic coherent intensity | Real detector calibration and loading equivalence |
| Sphere-to-disk geometry bridge | `canonicalProjectedCosineMeasure_eq_disk`, `hemisphereConeDerivative_det`, `nativeProjectedCap_measure` | Actual canonical solid angle, cone Jacobian r²/z, radial integration and equality of projected measures | No extra geometric normalization axiom |
| Lambertian physical normalization | `projectedCosineMeasure_mass`, `lambertian_integral`, `hemisphereCosineIntegral_const`, `lambertian_hemisphere_integral`, `lambertian_canonical_sphere`, `constant_brdf_unique` | Derivation of π in projected coordinates and polar solid-angle coordinates; ρ/π normalization and uniqueness | A microscopic material model is not derived |
| UT7 | `blockResolvent_left`, `blockResolvent_right`, `blockResolvent_norm_le` | Banach-ring resolvent from an r-step norm gap; quantitative inverse bound | A scene-specific gap if not supplied by an instantiated model |
| Truncation error | `event_series_remainder`, `event_series_remainder_norm` | Exact remainder R K^N and its norm bound | Same explicit r-step gap |
| UT8 | `event_series_summable`, `event_series_hasSum` | Ordinary event-order Neumann series, not only block grouping | Same explicit r-step gap and completeness conditions |
| Concrete spectral-gap instance | `halfAbsorbingField_gap`, `halfAbsorbingField_unique` | Explicit L² uniform-loss model with proved contraction and unique solution | General scattering/geometry gap |
| UT6 / UT9 linear criterion | `kernelIncluded_iff_sameFiberInvariant` | Linear kernel inclusion iff linear target fiber constancy | Nonlinear global recovery does not follow from a Jacobian test alone |
| Finite-data obstruction | `finite_data_no_full_decoder` | No decoder of an infinite-dimensional whole state from finite linear data | Does not preclude a restricted target quotient |
| UT10 global nonlinear criterion | `fiberConstant_iff_decoder`, `fiberDecoder_apply` | Arbitrary functions; total decoder with chosen default outside observed range | Actual target constancy for a given physical parameter class |
| Quantitative decoder | `decoder_stable_on_range`, `cubicObservation_has_stable_decoder` | Stability on observed range; concrete nonlinear F(x)=x+x³ example | No stable arbitrary extension to all noisy data is claimed |
| UT12 / UT13 | `bridge_reconstruction_bound`, `bridge_reconstruction_lipschitz` | Exact bookkeeping of model, residual, data and inverse errors | True inverse modulus and physical bridge constants |
| Equation-residual bridge | `field_error_of_residual`, `receiver_error_of_residual`, `geometric_optics_rate` | PDE-residual plus stable inverse implies field/data error and a rate | Maxwell graph realization, uniform stability and actual GO/WKB residual rate |
| Coherent-intensity bridge | `coherent_receiver_error_of_residual`, `coherent_intensity_not_additive` | Residual-to-quadratic-pixel error and exact interference counterexample | Coherence/decoherence and amplitude bounds in a physical contract |
| UT14 | `kernel_combined` | Paired linear channel kernel is the intersection | Channel correctness in actual receiver contract |
| UT15 caveat | `partial_channel_gain`, `partial_gain_not_full_identifiability` | One removed dark direction does not imply full target identifiability | Full physical null-space audit |
| Empirical validation | `docs/VALIDATION_INPUTS.md` | Required inputs and restrictions documented | No empirical/independent-GT result exists for this extension |

Administrative status equalities in `Scope.lean` are not physical proofs. The authoritative mathematical evidence is the compiled theorem statement and its audited Lean axiom dependencies.

## Material-derived physical subclasses

| Subclass / obligation | Main checked declarations | Derived conclusion | Retained scope boundary |
|---|---|---|---|
| Dissipative Maxwell energy | `maxwell_material_energy_identity`, `maxwell_weighted_loss_bound`, `maxwell_weighted_boundary_budget` | Explicit frequency/loss inverse bound, including boundary budget | Both electric and magnetic losses positive; actual Green domain required |
| Full Fourier L² problem | `countable_maxwell_exists`, `maxwell_fourier_unique`, `latticeMaxwellProblem_has_solution_of_im_pos`, `fourier_maxwell_gauss` | Constructed untruncated solution, uniqueness, actual curl graph, source-linked Gauss constraints | Homogeneous Fourier model; spatial Fourier/trace correspondence not claimed |
| No-loss obstruction | `lossless_maxwell_mode_no_uniform_inverse` | A nonzero resonant kernel rules out a universal lossless inverse estimate | Negative result, not an approximation failure to hide |
| Receiver energy | `maxwell_receiver_error_of_residual`, `maxwell_receiver_coherent_intensity_error_of_residual` | Explicit two-channel gain/frequency, intensity amplitude factor | Bounded forward channels, not parameter recovery |
| Computed geometric-optics residual | `complexWKBResidualE_exact`, `complexWKBResidualH_exact`, `complexWKB_L2_error`, `complexWKB_L2_rate` | Actual classical-curl residual and finite-energy error/rate in the declared complex-eikonal class | Homogeneous material, attenuation, exact reference, finite derivatives, Green compatibility and uniform high-frequency hypotheses |
| Physical nonlinear forward map | `lossyModeObservation`, `excitedModeObservation_injective` | Constructed Maxwell coefficient-to-full-mode map is globally injective on its excited class | Full complex E,H; fixed source/mode; no RGB/intensity claim |
| Explicit decoder and stability | `fullModeMaterialDecoder_of_equations`, `fullModeMaterialDecoder_stable_on` | Actual rational decoder and derived inverse constant | Material bounds, nonvanishing excitation, observed-range restriction |
| Polarized ideal Lambertian | `polarizedLambertian_integrable_illumination`, `polarizedLambertian_scalar_reduction` | Canonical-sphere Mueller flux/passivity and scalar BSDF correspondence | Ideal depolarizing diffuse constitutive class |
| Concrete angular transport | `angularLambertianTransport_norm`, `angularLambertianTransport_neumann`, `angularLambertianTransport_exists_unique` | Exact norm abs(ρ); inverse norm ≤1/(1-ρ); ordinary event-series convergence | Whole angular L², but ideal homogeneous well-mixed scattering and 0≤ρ<1 |

Detailed signs, units, hypotheses and exclusions are recorded in `docs/MAXWELL_ENERGY_AND_WKB.md`. No model-subclass result closes the empirical validation gate.
