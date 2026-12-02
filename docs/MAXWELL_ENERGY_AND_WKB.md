# Maxwell energy, solvability and geometric-optics contract

This document describes mathematical model classes, not experimental verification. The authoritative verification evidence for a delivered revision is `BUILD_RECEIPT.json` together with `SOURCE_SHA256.json`. A theorem about a selected model class is not a certificate for an arbitrary optical scene.

## 1. Physical signs and energy units

The convention is exp(-i omega t). The two residuals are

```
R_E = -curl H - i omega epsilon E
R_H =  curl E - i omega mu H.
```

The constitutive hypothesis is a material-loss inequality, not an assumed inverse estimate:

```
a ||u||² <= Im <u, epsilon u>
b ||v||² <= Im <v, mu v>,       a,b > 0.
```

For scalar isotropic materials these follow from `a <= Im epsilon` and `b <= Im mu`. The exact work identity includes the Green boundary defect

```
B = Re <E, curl H> - Re <H, curl E>.
```

In particular, the material-weighted field norm and its dual residual norm are

```
W² = a ||E||² + b ||H||²
D² = ||R_E||²/a + ||R_H||²/b.
```

The proved inequality for B=0 is `W <= D/omega`. With only `B <= beta`, the retained budget is `omega² W² <= D² + 2 omega beta`. The weights keep separate electric and magnetic constitutive scaling. A common alpha bound is a declared normalized-material specialization, not an implicit equality of physical electric/magnetic units.

**Regime restriction:** both loss weights are strictly positive. In particular these theorems must not be advertised for a lossless medium or for an arbitrary nonmagnetic material whose magnetic loss is zero. A lossless resonant Maxwell mode supplies a nonzero kernel and rules out an unrestricted uniform inverse estimate.

## 2. Actual infinite-dimensional Fourier model

`MaxwellEnergyField` and the existing `MaxwellField` use the same Euclidean complex three-component L² space. The Fourier curl is the actual symbol `i (k cross u)` for real wave vector k. Its self-adjoint identity is proved by component algebra. Integrating this identity proves Green cancellation on the full L² curl graph.

`FourierCurlGraph` requires the field and its actual Fourier curl to be in L². Curl is not declared bounded on all L². The lattice model is the entire index set Z³ with counting measure and k(n)=n; no finite support or spectral cutoff is imposed.

For every mode, material loss proves injectivity of the six-component Maxwell symbol. Finite-dimensional injectivity gives surjectivity and defines its inverse. The bound is uniform in k. Pointwise application to arbitrary L² sources is dominated by a constant times the sum of the two source norms, proving that the resulting fields remain L². The curl outputs are then constructed from the equations and shown to be the actual Fourier curls. This proves existence rather than assuming it. The difference energy estimate proves uniqueness.

`latticeMaxwellProblem` instantiates the earlier Maxwell interface. Its curl graph is concrete, its energy-boundary predicate records the proved cancellation, and its Gauss constraints follow from the curl equations and source continuity. Charge is not incorrectly asserted to be an arbitrary L² function.

**Not included:** a spatial Fourier-isometry theorem on a particular torus, arbitrary curved boundaries, spatially variable/anisotropic material existence, measured dispersive constitutive data, or a boundary trace theorem for a real device. The lower norm gap on the Fourier graph must not be relabeled as an unproved spectral theorem for such a spatial operator.

## 3. Forward field and receiver stability

For bounded complex-linear channels `M_E`, `M_H`, define

```
G = sqrt(||M_E||²/a + ||M_H||²/b).
```

The receiver amplitude error is at most G times the weighted field error. Thus an equation residual budget D yields an amplitude error `G D/omega` in a common Green domain. The coherent intensity bound additionally retains the sum of the two amplitude magnitudes. Intensity is not silently replaced by a complex-linear channel.

These estimates are forward error propagation, not material identifiability or recovery from finite RGB/aperture observations.

## 4. Requirements for an actual geometric-optics rate

The generic residual-rate theorem alone is not a construction of a geometric-optics approximation. A concrete ansatz must establish its eikonal/polarization cancellation and compute the remaining amplitude-derivative residual. A modulus-at-most-one complex phase then contracts L², so the amplitude-derivative norm controls the actual residual without postulating a final field-error estimate.

The declared homogeneous test class uses a complex eikonal, not a real characteristic inconsistent with strict material loss. Its boundary compatibility and finite-energy amplitude derivatives remain explicit obligations. A high-frequency O(h) deduction with omega=1/h additionally requires loss weights and derivative budgets uniform in h. A frequency-dependent loss tending to zero can destroy the claimed rate. A fixed-frequency passivity statement does not supply those uniform hypotheses.

This contract does not assert arbitrary-variable-medium WKB transport, caustic control, multiple scattering/ray limits, an incoherent radiance limit, or a Maxwell-to-BSDF theorem for measured rough materials.

## 5. Inverse and empirical boundaries

The nonlinear forward map is the constructed mode solution for each homogeneous lossy pair (epsilon,mu), with fixed source, frequency, wave vector and declared normalized component units. On the class with E != 0 and H != 0 the explicit decoder is

```
epsilon = <E, -Ck H - sourceE> / (i omega <E,E>)
mu      = <H,  Ck E - sourceH> / (i omega <H,H>).
```

The equations prove these identities. Nonzero excitation is a substantive restriction, not a supplied final injectivity estimate. A nonzero electric-only source provides a kernel-checked nonempty example. On any declared class satisfying ||epsilon|| <= M_epsilon, ||mu|| <= M_mu, ||E|| >= m_E > 0 and ||H|| >= m_H > 0, the derived inverse constant is

```
L = max((||Ck|| + omega M_epsilon)/(omega m_E),
        (||Ck|| + omega M_mu)/(omega m_H)).
```

Only the finite three-component mode curl Ck is a bounded map here; this does not assert boundedness of curl on full L². The explicit decoder is L-Lipschitz on the observed range of the declared class. Its totalized values at zero denominators and its behavior outside that range are not a robust noisy-data guarantee. Full complex E,H are not finite-aperture intensity or RGB; a change in measurement normalization rescales the stated constant.

The ideal Lambertian/depolarizing class is a declared diffuse macroscopic model. Its canonical spherical cosine normalization does not say that every Maxwell material is Lambertian or depolarizing.

No real-material or independent-ground-truth experiment is authorized by a successful mathematical build. Such work needs explicit permitted input paths, provenance, a physical parameter/source/receiver contract, independent truth and a freeze-before-score protocol; see `VALIDATION_INPUTS.md`.

## 6. A concrete nontrivial angular transport

The actual ideal Lambertian angular operator on canonical cosine-weighted sphere L² is

```
K_rho f = (rho/pi) integral f dmu_cos.
```

The unit constant mode 1/sqrt(pi) is normalized using the proved measure mass pi. Its eigenvector identity and Cauchy-Schwarz establish the exact operator norm |rho|. Thus a declared reflectivity 0<=rho<1 gives a strict gap and an inverse bound 1/(1-rho), with ordinary Neumann-series convergence and a unique solution for every L² source. No final norm-gap assumption is supplied for this instance. The rho=1 case has norm one. This is an ideal homogeneous well-mixed angular model, not a derivation of arbitrary geometrical scene transport from Maxwell.
