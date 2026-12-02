module
public import GlobalLightfieldTheory.Physical.Polarization
public import GlobalLightfieldTheory.Physical.HemisphereProjection
public import GlobalLightfieldTheory.Physical.LambertianBSDF
@[expose] public section
noncomputable section
open MeasureTheory
namespace GlobalLightfieldTheory

/-! An ideal fully depolarizing diffuse class, with the fixed positive-z surface normal.
This is a constitutive Mueller model, not a claim about every Lambertian surface or a
Maxwell derivation for arbitrary rough materials. -/

/-- The real linear Mueller action that retains only scaled intensity. -/
def depolarizingEffect (c : ℝ) : StokesVector →ₗ[ℝ] StokesVector where
  toFun s := ![c * s 0, 0, 0, 0]
  map_add' s t := by
    ext i
    fin_cases i <;> simp [mul_add]
  map_smul' r s := by
    ext i
    fin_cases i <;> simp [smul_eq_mul, mul_left_comm]

theorem depolarizingEffect_admissible (c : ℝ) (hc : 0 ≤ c)
    (s : StokesVector) (hs : StokesAdmissible s) :
    StokesAdmissible (depolarizingEffect c s) := by
  constructor
  · change 0 ≤ c * s 0
    exact mul_nonneg hc hs.1
  · change (0 : ℝ) ^ 2 + 0 ^ 2 + 0 ^ 2 ≤ (c * s 0) ^ 2
    simpa using sq_nonneg (c * s 0)

/-- Nonnegative ideal depolarization as an actual cone-preserving Mueller channel. -/
def depolarizingChannel (c : ℝ) (hc : 0 ≤ c) : MuellerChannel where
  effect := depolarizingEffect c
  preserves := depolarizingEffect_admissible c hc

@[simp] theorem depolarizingChannel_apply (c : ℝ) (hc : 0 ≤ c) (s : StokesVector) :
    (depolarizingChannel c hc).effect s = ![c * s 0, 0, 0, 0] := rfl

theorem depolarizingChannel_admissible (c : ℝ) (hc : 0 ≤ c)
    (s : StokesVector) (hs : StokesAdmissible s) :
    StokesAdmissible ((depolarizingChannel c hc).effect s) :=
  (depolarizingChannel c hc).preserves s hs

/-- Canonical solid angle on the actual unit sphere, weighted by positive outward cosine. -/
abbrev polarizedLambertianCosineMeasure : Measure UnitDirection :=
  canonicalSolidAngle.withDensity (fun w => ENNReal.ofReal (w.val 2))

/-- Its mass is derived using the proved canonical sphere-to-disk cosine projection. -/
theorem polarizedLambertianCosineMeasure_mass :
    polarizedLambertianCosineMeasure Set.univ = ENNReal.ofReal Real.pi := by
  have hp : Measurable (fun w : UnitDirection => hemisphereProject w.val) :=
    (hemisphereProject_continuous.comp continuous_subtype_val).measurable
  have hm := congrArg (fun ν : Measure ProjectedHemisphere => ν Set.univ)
    canonicalProjectedCosineMeasure_eq_disk
  unfold canonicalProjectedCosineMeasure at hm
  rw [Measure.map_apply hp MeasurableSet.univ, Set.preimage_univ,
    projectedCosineMeasure_mass] at hm
  exact hm

instance polarizedLambertianCosineMeasure_finite : IsFiniteMeasure polarizedLambertianCosineMeasure :=
  ⟨by rw [polarizedLambertianCosineMeasure_mass]; exact ENNReal.ofReal_lt_top⟩

/-- Ideal depolarizing Lambertian angular scattering, with coefficient rho/pi.
Passivity additionally requires rho ≤ 1; nonnegativity alone is not passivity. -/
def polarizedLambertianChannel (ρ : ℝ) (hρ0 : 0 ≤ ρ)
    (_wi _wo : UnitDirection) : MuellerChannel :=
  depolarizingChannel (lambertianBRDF ρ) (lambertianBRDF_nonneg hρ0)

@[simp] theorem polarizedLambertianChannel_apply (ρ : ℝ) (hρ0 : 0 ≤ ρ)
    (wi wo : UnitDirection) (s : StokesVector) :
    (polarizedLambertianChannel ρ hρ0 wi wo).effect s =
      ![(ρ / Real.pi) * s 0, 0, 0, 0] := rfl

theorem polarizedLambertianChannel_admissible (ρ : ℝ) (hρ0 : 0 ≤ ρ)
    (wi wo : UnitDirection) (s : StokesVector) (hs : StokesAdmissible s) :
    StokesAdmissible ((polarizedLambertianChannel ρ hρ0 wi wo).effect s) :=
  (polarizedLambertianChannel ρ hρ0 wi wo).preserves s hs

/-- Outgoing cosine-weighted intensity for a fixed incident Stokes vector is rho times s0. -/
theorem polarizedLambertianChannel_sphere_energy (ρ : ℝ) (hρ0 : 0 ≤ ρ)
    (wi : UnitDirection) (s : StokesVector) :
    (∫ wo : UnitDirection, (polarizedLambertianChannel ρ hρ0 wi wo).effect s 0
      ∂polarizedLambertianCosineMeasure) = ρ * s 0 := by
  change (∫ _wo : UnitDirection, lambertianBRDF ρ * s 0
    ∂polarizedLambertianCosineMeasure) = ρ * s 0
  rw [integral_mul_const]
  exact congrArg (fun r : ℝ => r * s 0) (lambertian_canonical_sphere ρ)

/-- The canonical projected cosine measure gives exactly the same intensity normalization. -/
theorem polarizedLambertianChannel_projected_energy (ρ : ℝ) (s : StokesVector) :
    (∫ _q : ProjectedHemisphere, lambertianBRDF ρ * s 0
      ∂canonicalProjectedCosineMeasure) = ρ * s 0 := by
  rw [canonicalProjectedCosineMeasure_eq_disk, integral_mul_const, lambertian_integral]

theorem polarizedLambertianChannel_integrated_passive (ρ : ℝ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (wi : UnitDirection)
    (s : StokesVector) (hs : StokesAdmissible s) :
    (∫ wo : UnitDirection, (polarizedLambertianChannel ρ hρ0 wi wo).effect s 0
      ∂polarizedLambertianCosineMeasure) ≤ s 0 := by
  rw [polarizedLambertianChannel_sphere_energy]
  calc
    ρ * s 0 ≤ 1 * s 0 := mul_le_mul_of_nonneg_right hρ1 hs.1
    _ = s 0 := one_mul _

/-- Incoming intensity irradiance, on the same canonical sphere cosine measure. -/
def polarizedLambertianIrradiance (incoming : UnitDirection → StokesVector) : ℝ :=
  ∫ wi : UnitDirection, incoming wi 0 ∂polarizedLambertianCosineMeasure

/-- Componentwise angular integration of the actual Mueller channel.
For physical illumination, incoming intensity integrability is supplied explicitly below. -/
def polarizedLambertianOutgoing (ρ : ℝ) (hρ0 : 0 ≤ ρ)
    (incoming : UnitDirection → StokesVector) (wo : UnitDirection) : StokesVector :=
  fun j => ∫ wi : UnitDirection,
    (polarizedLambertianChannel ρ hρ0 wi wo).effect (incoming wi) j
      ∂polarizedLambertianCosineMeasure

theorem polarizedLambertian_incident_intensity_integrable (ρ : ℝ) (hρ0 : 0 ≤ ρ)
    (incoming : UnitDirection → StokesVector)
    (hin : Integrable (fun wi => incoming wi 0) polarizedLambertianCosineMeasure)
    (wo : UnitDirection) :
    Integrable (fun wi => (polarizedLambertianChannel ρ hρ0 wi wo).effect (incoming wi) 0)
      polarizedLambertianCosineMeasure := by
  change Integrable (fun wi => lambertianBRDF ρ * incoming wi 0) polarizedLambertianCosineMeasure
  exact hin.const_mul _

/-- Integrating the angular channel yields unpolarized rho/pi times irradiance. -/
theorem polarizedLambertianOutgoing_eq (ρ : ℝ) (hρ0 : 0 ≤ ρ)
    (incoming : UnitDirection → StokesVector) (wo : UnitDirection) :
    polarizedLambertianOutgoing ρ hρ0 incoming wo =
      ![lambertianBRDF ρ * polarizedLambertianIrradiance incoming, 0, 0, 0] := by
  funext j
  fin_cases j
  · change (∫ wi : UnitDirection, lambertianBRDF ρ * incoming wi 0
      ∂polarizedLambertianCosineMeasure) =
      lambertianBRDF ρ * polarizedLambertianIrradiance incoming
    exact integral_const_mul _ _
  · change (∫ _wi : UnitDirection, (0 : ℝ) ∂polarizedLambertianCosineMeasure) = 0
    simp
  · change (∫ _wi : UnitDirection, (0 : ℝ) ∂polarizedLambertianCosineMeasure) = 0
    simp
  · change (∫ _wi : UnitDirection, (0 : ℝ) ∂polarizedLambertianCosineMeasure) = 0
    simp

@[simp] theorem polarizedLambertianOutgoing_intensity (ρ : ℝ) (hρ0 : 0 ≤ ρ)
    (incoming : UnitDirection → StokesVector) (wo : UnitDirection) :
    polarizedLambertianOutgoing ρ hρ0 incoming wo 0 =
      lambertianBRDF ρ * polarizedLambertianIrradiance incoming := by
  rw [polarizedLambertianOutgoing_eq]
  rfl

theorem polarizedLambertianIrradiance_nonneg (incoming : UnitDirection → StokesVector)
    (hs : ∀ᵐ wi ∂polarizedLambertianCosineMeasure, StokesAdmissible (incoming wi)) :
    0 ≤ polarizedLambertianIrradiance incoming := by
  apply integral_nonneg_of_ae
  filter_upwards [hs] with wi hwi
  exact hwi.1

theorem polarizedLambertianOutgoing_admissible (ρ : ℝ) (hρ0 : 0 ≤ ρ)
    (incoming : UnitDirection → StokesVector)
    (hs : ∀ᵐ wi ∂polarizedLambertianCosineMeasure, StokesAdmissible (incoming wi))
    (wo : UnitDirection) :
    StokesAdmissible (polarizedLambertianOutgoing ρ hρ0 incoming wo) := by
  rw [polarizedLambertianOutgoing_eq]
  constructor
  · change 0 ≤ lambertianBRDF ρ * polarizedLambertianIrradiance incoming
    exact mul_nonneg (lambertianBRDF_nonneg hρ0) (polarizedLambertianIrradiance_nonneg incoming hs)
  · change (0 : ℝ) ^ 2 + 0 ^ 2 + 0 ^ 2 ≤
      (lambertianBRDF ρ * polarizedLambertianIrradiance incoming) ^ 2
    simpa using sq_nonneg (lambertianBRDF ρ * polarizedLambertianIrradiance incoming)

theorem polarizedLambertianOutgoing_intensity_integrable (ρ : ℝ) (hρ0 : 0 ≤ ρ)
    (incoming : UnitDirection → StokesVector) :
    Integrable (fun wo => polarizedLambertianOutgoing ρ hρ0 incoming wo 0)
      polarizedLambertianCosineMeasure := by
  simpa only [polarizedLambertianOutgoing_intensity] using
    (integrable_const (lambertianBRDF ρ * polarizedLambertianIrradiance incoming) :
      Integrable (fun _ : UnitDirection => lambertianBRDF ρ * polarizedLambertianIrradiance incoming)
        polarizedLambertianCosineMeasure)

theorem polarizedLambertianOutgoing_energy (ρ : ℝ) (hρ0 : 0 ≤ ρ)
    (incoming : UnitDirection → StokesVector) :
    (∫ wo : UnitDirection, polarizedLambertianOutgoing ρ hρ0 incoming wo 0
      ∂polarizedLambertianCosineMeasure) = ρ * polarizedLambertianIrradiance incoming := by
  simp_rw [polarizedLambertianOutgoing_intensity]
  rw [integral_mul_const]
  exact congrArg (fun r : ℝ => r * polarizedLambertianIrradiance incoming)
    (lambertian_canonical_sphere ρ)

theorem polarizedLambertianOutgoing_passive (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (incoming : UnitDirection → StokesVector)
    (hs : ∀ᵐ wi ∂polarizedLambertianCosineMeasure, StokesAdmissible (incoming wi)) :
    (∫ wo : UnitDirection, polarizedLambertianOutgoing ρ hρ0 incoming wo 0
      ∂polarizedLambertianCosineMeasure) ≤ polarizedLambertianIrradiance incoming := by
  rw [polarizedLambertianOutgoing_energy]
  calc
    ρ * polarizedLambertianIrradiance incoming ≤ 1 * polarizedLambertianIrradiance incoming :=
      mul_le_mul_of_nonneg_right hρ1 (polarizedLambertianIrradiance_nonneg incoming hs)
    _ = polarizedLambertianIrradiance incoming := one_mul _

/-- A physical illumination certificate retains integrable incident intensity explicitly,
along with admissibility, the exact reflected flux, and integrated passivity. -/
theorem polarizedLambertian_integrable_illumination (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (incoming : UnitDirection → StokesVector)
    (hin : Integrable (fun wi => incoming wi 0) polarizedLambertianCosineMeasure)
    (hs : ∀ᵐ wi ∂polarizedLambertianCosineMeasure, StokesAdmissible (incoming wi)) :
    (∀ wo, Integrable
      (fun wi => (polarizedLambertianChannel ρ hρ0 wi wo).effect (incoming wi) 0)
      polarizedLambertianCosineMeasure) ∧
    (∀ wo, StokesAdmissible (polarizedLambertianOutgoing ρ hρ0 incoming wo)) ∧
    (∫ wo : UnitDirection, polarizedLambertianOutgoing ρ hρ0 incoming wo 0
      ∂polarizedLambertianCosineMeasure) = ρ * polarizedLambertianIrradiance incoming ∧
    (∫ wo : UnitDirection, polarizedLambertianOutgoing ρ hρ0 incoming wo 0
      ∂polarizedLambertianCosineMeasure) ≤ polarizedLambertianIrradiance incoming := by
  exact ⟨fun wo => polarizedLambertian_incident_intensity_integrable ρ hρ0 incoming hin wo,
    fun wo => polarizedLambertianOutgoing_admissible ρ hρ0 incoming hs wo,
    polarizedLambertianOutgoing_energy ρ hρ0 incoming,
    polarizedLambertianOutgoing_passive ρ hρ0 hρ1 incoming hs⟩

/-- For projected scalar illumination, the polarized model reduces to the existing
Lambertian BSDF outgoing law, through the canonical sphere-to-disk measure map. -/
theorem polarizedLambertian_scalar_reduction (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (L : ProjectedHemisphere → ℝ) (hL : Integrable L projectedCosineMeasure)
    (wo : UnitDirection) :
    polarizedLambertianOutgoing ρ hρ0
      (fun wi => ![L (hemisphereProject wi.val), 0, 0, 0]) wo 0 =
      (lambertianKernel Unit ρ hρ0 hρ1).outgoing () L (hemisphereProject wo.val) := by
  rw [polarizedLambertianOutgoing_intensity, lambertianKernel_outgoing]
  change (ρ / Real.pi) * (∫ wi : UnitDirection, L (hemisphereProject wi.val)
    ∂polarizedLambertianCosineMeasure) = (ρ / Real.pi) * (∫ q, L q ∂projectedCosineMeasure)
  apply congrArg (fun r : ℝ => (ρ / Real.pi) * r)
  have hp : Measurable (fun wi : UnitDirection => hemisphereProject wi.val) :=
    (hemisphereProject_continuous.comp continuous_subtype_val).measurable
  have hm : Measure.map (fun wi : UnitDirection => hemisphereProject wi.val)
      polarizedLambertianCosineMeasure = projectedCosineMeasure := by
    change canonicalProjectedCosineMeasure = projectedCosineMeasure
    exact canonicalProjectedCosineMeasure_eq_disk
  have hLm : AEStronglyMeasurable L
      (Measure.map (fun wi : UnitDirection => hemisphereProject wi.val)
        polarizedLambertianCosineMeasure) := by
    rw [hm]
    exact hL.aestronglyMeasurable
  have hmap := integral_map hp.aemeasurable hLm
  rw [hm] at hmap
  exact hmap.symm
end GlobalLightfieldTheory
