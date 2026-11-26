# Formalization map

The source is `nonlambert_unified_fullfield_theorem_20261114.md` and its linked theory notes. This map identifies the Lean-level correspondence and its limits.

| Source claim | Lean declaration | Formalized statement | Boundary |
|---|---|---|---|
| UT2–UT3 | `TransportModel` | Typed source, event, loaded/unloaded state, observation and target fields | Interface only; no physical operator is instantiated |
| Lambertian special case | `LambertianBSDF.toBSDF_response` | Constant response is an element of the abstract BSDF family | Does not derive the physical `ρ/π` normalization |
| UT7 finite analogue | `finite_geometric_sum`, `finite_geometric_inverse` | Finite geometric identity; inverse when `K^n = 0` | Does not prove an infinite Neumann series or spectral-gap bound |
| UT6 / UT9 linearized criterion | `kernelIncluded_iff_sameFiberInvariant` | Kernel inclusion iff linear target is constant on fibers of a linear observation | Applies to linear maps over the stated module structures |
| UT10 factorization implication | `factorsThrough_sameFiberInvariant` | Any supplied decoder makes the target constant on observation fibers | Does not construct a decoder from arbitrary nonlinear fiber constancy |
| UT14 | `kernel_combined` | Paired channel kernel is the intersection of component kernels | Algebraic identity for two linear channels |
| UT15 partial observation | `partial_channel_gain` | One specified old-dark direction leaves the combined kernel if the added channel detects it | Does not say every target-relevant dark direction is removed |
| Partial-gain caveat | `partial_gain_not_full_identifiability` | Explicit two-coordinate counterexample | Abstract linear algebra, not a scene simulation |
| Maxwell/experiment gates | `Scope.lean` declarations | Explicitly mark Maxwell bridge, experiment and independent GT as unformalized | No evidence or validation is implied |

`SameFiberInvariant` is exact for linear maps and is a linearized/local analogue of the source's nonlinear fiber condition. Global nonlinear recovery and quantitative stability require additional assumptions and are not claimed here.
