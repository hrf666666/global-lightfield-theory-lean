module
public import GlobalLightfieldTheory.Physical.PolarizedLambertian
@[expose] public section
noncomputable section
open MeasureTheory
namespace GlobalLightfieldTheory.Tests.PolarizedLambertian
open GlobalLightfieldTheory

example (c : ℝ) (hc : 0 ≤ c) (s t : StokesVector) :
    (depolarizingChannel c hc).effect (s + t) =
      (depolarizingChannel c hc).effect s + (depolarizingChannel c hc).effect t :=
  (depolarizingChannel c hc).effect.map_add s t

example (c r : ℝ) (hc : 0 ≤ c) (s : StokesVector) :
    (depolarizingChannel c hc).effect (r • s) =
      r • (depolarizingChannel c hc).effect s :=
  (depolarizingChannel c hc).effect.map_smul r s

example (c : ℝ) (hc : 0 ≤ c) (s : StokesVector) :
    (depolarizingChannel c hc).effect s = ![c * s 0, 0, 0, 0] :=
  depolarizingChannel_apply c hc s

example : (depolarizingChannel 1 (by norm_num)).effect ![1, 1, 0, 0] =
    ![1, 0, 0, 0] := by
  rw [depolarizingChannel_apply]
  norm_num

example (c : ℝ) (hc : 0 ≤ c) (s : StokesVector) (hs : StokesAdmissible s) :
    StokesAdmissible ((depolarizingChannel c hc).effect s) :=
  depolarizingChannel_admissible c hc s hs

example : polarizedLambertianCosineMeasure Set.univ = ENNReal.ofReal Real.pi :=
  polarizedLambertianCosineMeasure_mass

example (ρ : ℝ) (hρ : 0 ≤ ρ) (wi : UnitDirection) (s : StokesVector) :
    (∫ wo : UnitDirection, (polarizedLambertianChannel ρ hρ wi wo).effect s 0
      ∂polarizedLambertianCosineMeasure) = ρ * s 0 :=
  polarizedLambertianChannel_sphere_energy ρ hρ wi s

example (ρ : ℝ) (s : StokesVector) :
    (∫ _q : ProjectedHemisphere, lambertianBRDF ρ * s 0
      ∂canonicalProjectedCosineMeasure) = ρ * s 0 :=
  polarizedLambertianChannel_projected_energy ρ s

example (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (wi : UnitDirection) (s : StokesVector) (hs : StokesAdmissible s) :
    (∫ wo : UnitDirection, (polarizedLambertianChannel ρ hρ0 wi wo).effect s 0
      ∂polarizedLambertianCosineMeasure) ≤ s 0 :=
  polarizedLambertianChannel_integrated_passive ρ hρ0 hρ1 wi s hs

example (ρ : ℝ) (hρ0 : 0 ≤ ρ) (incoming : UnitDirection → StokesVector)
    (hs : ∀ᵐ wi ∂polarizedLambertianCosineMeasure, StokesAdmissible (incoming wi))
    (wo : UnitDirection) :
    StokesAdmissible (polarizedLambertianOutgoing ρ hρ0 incoming wo) :=
  polarizedLambertianOutgoing_admissible ρ hρ0 incoming hs wo

example (ρ : ℝ) (hρ0 : 0 ≤ ρ) (incoming : UnitDirection → StokesVector) :
    (∫ wo : UnitDirection, polarizedLambertianOutgoing ρ hρ0 incoming wo 0
      ∂polarizedLambertianCosineMeasure) = ρ * polarizedLambertianIrradiance incoming :=
  polarizedLambertianOutgoing_energy ρ hρ0 incoming

example (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (incoming : UnitDirection → StokesVector)
    (hs : ∀ᵐ wi ∂polarizedLambertianCosineMeasure, StokesAdmissible (incoming wi)) :
    (∫ wo : UnitDirection, polarizedLambertianOutgoing ρ hρ0 incoming wo 0
      ∂polarizedLambertianCosineMeasure) ≤ polarizedLambertianIrradiance incoming :=
  polarizedLambertianOutgoing_passive ρ hρ0 hρ1 incoming hs

example (incoming : UnitDirection → StokesVector) (wo : UnitDirection) :
    polarizedLambertianOutgoing 0 (by norm_num) incoming wo = 0 := by
  rw [polarizedLambertianOutgoing_eq]
  ext i
  fin_cases i <;> simp [lambertianBRDF]

example (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (L : ProjectedHemisphere → ℝ) (hL : Integrable L projectedCosineMeasure)
    (wo : UnitDirection) :
    polarizedLambertianOutgoing ρ hρ0
      (fun wi => ![L (hemisphereProject wi.val), 0, 0, 0]) wo 0 =
      (lambertianKernel Unit ρ hρ0 hρ1).outgoing () L (hemisphereProject wo.val) :=
  polarizedLambertian_scalar_reduction ρ hρ0 hρ1 L hL wo

example (ρ : ℝ) (hρ0 : 0 ≤ ρ) (incoming : UnitDirection → StokesVector)
    (hin : Integrable (fun wi => incoming wi 0) polarizedLambertianCosineMeasure)
    (wo : UnitDirection) :
    Integrable (fun wi => (polarizedLambertianChannel ρ hρ0 wi wo).effect (incoming wi) 0)
      polarizedLambertianCosineMeasure :=
  polarizedLambertian_incident_intensity_integrable ρ hρ0 incoming hin wo

example (ρ : ℝ) (hρ0 : 0 ≤ ρ) (incoming : UnitDirection → StokesVector) :
    Integrable (fun wo => polarizedLambertianOutgoing ρ hρ0 incoming wo 0)
      polarizedLambertianCosineMeasure :=
  polarizedLambertianOutgoing_intensity_integrable ρ hρ0 incoming

end GlobalLightfieldTheory.Tests.PolarizedLambertian

#print axioms GlobalLightfieldTheory.depolarizingChannel_admissible
#print axioms GlobalLightfieldTheory.polarizedLambertianCosineMeasure_mass
#print axioms GlobalLightfieldTheory.polarizedLambertianChannel_sphere_energy
#print axioms GlobalLightfieldTheory.polarizedLambertianChannel_integrated_passive
#print axioms GlobalLightfieldTheory.polarizedLambertianOutgoing_energy
#print axioms GlobalLightfieldTheory.polarizedLambertian_integrable_illumination
#print axioms GlobalLightfieldTheory.polarizedLambertian_scalar_reduction
