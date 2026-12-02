# Completion audit against the full goal

This audit preserves the full goal. It distinguishes proved mathematical deductions from the remaining physical and validation obligations. It must not be read as a certificate that every goal item is complete.

| Requirement | Implemented evidence | Goal-level status |
|---|---|---|
| Concrete light-field function space | L² Stokes space on position × unit sphere, with a canonical angular measure of mass 4π | Mathematical model implemented; particular scene measure remains input |
| Maxwell model | Explicit coordinate equations, graph-domain contract, exact nonzero homogeneous plane wave | Concrete model/instance implemented; general material/boundary theorem open |
| BSDF, polarization and receivers | Passive measurable kernel interface, Lambertian instance, Jones/Stokes identity, aperture functional and coherent pixel | Mathematical components implemented; actual material/detector coefficients unvalidated |
| Infinite-dimensional spectral gap, inverse and convergence | Block-gap implication, norm bound, ordinary Neumann series; concrete uniform-loss L² gap | General functional-analytic theorem implemented; actual full-scene gap open |
| Maxwell-to-geometric-optics bound under justified hypotheses | Exact-equation residual + stable inverse implies field/receiver error; conditional convergence rate | Propagation theorem implemented; general Maxwell/GO hypotheses not proved |
| Nonlinear global identifiability and decoder existence | Exact fiber-constancy iff decoder; concrete nonlinear stable inverse example | General mathematical criterion implemented; physical parameter class still needs verification |
| Quantitative target stability | Modulus/Lipschitz recovery budget and stable decoder on range | Conditional theorem implemented; uniform physical inverse constant open |
| Physical Lambertian normalization | Disk-area and polar-integral derivations of π; constant-BRDF uniqueness; passive BSDF instance | Mathematical Lambertian material-class law implemented |
| Real-material and independent-GT validation | No authorized data paths or independent protocol supplied | Not executed; remains open |
| Publish verified expanded repository | Full build, axiom audit, source/credential scan and commit/remote verification required | Full root/example/axiom build passed; see BUILD_RECEIPT.json; this expansion is not yet published (see PUBLICATION_STATUS.md) |

Additional geometry obligation: the sphere-to-projected-cosine/spherical-coordinate measure correspondence is not yet separately formalized.

No theorem name, test count or clean Git state substitutes for the open physical assumptions. The overall goal remains incomplete until the applicable scene-specific assumptions and authorized independent validation are established.