module
public import GlobalLightfieldTheory.Physical.HemisphereSurfaceDensity
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
@[expose] public section
noncomputable section
open MeasureTheory Set
namespace GlobalLightfieldTheory

/-- Pushforward of a density pulled back through the same measurable map. -/
theorem projection_map_pullback_density {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (f : α → β) (hf : Measurable f) (g : β → ENNReal) (hg : Measurable g) :
    Measure.map f (μ.withDensity (fun x => g (f x))) = (Measure.map f μ).withDensity g := by
  ext s hs
  rw [Measure.map_apply hf hs, withDensity_apply _ (hs.preimage hf), withDensity_apply _ hs,
    setLIntegral_map hs hg hf]

def nativeSphereProject (w : NativeSphere3) : ProjectedHemisphere := hemisphereProject w.val
def nativeUpperSphere : Set NativeSphere3 := {w | 0 < w.val 2}

theorem nativeSphereProject_measurable : Measurable nativeSphereProject :=
  (hemisphereProject_continuous.comp continuous_subtype_val).measurable

theorem nativeUpperSphere_measurable : MeasurableSet nativeUpperSphere := by
  have hz : Continuous (fun w : NativeSphere3 => w.val 2) := by fun_prop
  exact (isOpen_lt continuous_const hz).measurableSet

theorem nativeProjectedCap_inter_disk (A : Set ProjectedHemisphere) :
    nativeSphereProject ⁻¹' A ∩ nativeUpperSphere = nativeProjectedCap (A ∩ Metric.ball 0 1) := by
  ext w
  constructor
  · rintro ⟨hA, hz⟩
    refine ⟨hz, hA, ?_⟩
    have hw : ‖w.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using w.property
    simpa only [Metric.mem_ball, dist_zero_right] using hemisphereProject_in_disk w.val hw hz
  · rintro ⟨hz, hA, hD⟩
    exact ⟨hA, hz⟩

/-- Upper solid angle in orthographic disk coordinates has the derived 1/z density. -/
theorem nativeSphereProject_surface_density :
    Measure.map nativeSphereProject ((volume : Measure Position3).toSphere.restrict nativeUpperSphere) =
      projectedCosineMeasure.withDensity (fun q => ENNReal.ofReal (1 / hemisphereLift q 2)) := by
  ext A hA
  rw [Measure.map_apply nativeSphereProject_measurable hA,
    Measure.restrict_apply (hA.preimage nativeSphereProject_measurable),
    nativeProjectedCap_inter_disk A, withDensity_apply _ hA, projectedCosineMeasure,
    Measure.restrict_restrict hA]
  exact nativeProjectedCap_measure (hA.inter Metric.isOpen_ball.measurableSet) inter_subset_right

theorem nativeSphere_projected_height (w : NativeSphere3) (hw : w ∈ nativeUpperSphere) :
    hemisphereLift (nativeSphereProject w) 2 = w.val 2 := by
  have hn : ‖w.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using w.property
  exact congrArg (fun v : Position3 => v 2) (hemisphereLift_project w.val hn hw)

/-- Weighting standard solid angle by the outward cosine exactly produces disk area. -/
theorem nativeSphereProject_cosine_measure :
    Measure.map nativeSphereProject
      ((volume : Measure Position3).toSphere.withDensity (fun w => ENNReal.ofReal (w.val 2))) =
      projectedCosineMeasure := by
  let σ := (volume : Measure Position3).toSphere
  let c : NativeSphere3 → ENNReal := fun w => ENNReal.ofReal (w.val 2)
  let z : ProjectedHemisphere → ENNReal := fun q => ENNReal.ofReal (hemisphereLift q 2)
  let invz : ProjectedHemisphere → ENNReal := fun q => ENNReal.ofReal (1 / hemisphereLift q 2)
  have hc : c = nativeUpperSphere.indicator c := by
    funext w
    by_cases hw : 0 < w.val 2
    · exact (Set.indicator_of_mem hw c).symm
    · have hz : c w = 0 := ENNReal.ofReal_eq_zero.mpr (not_lt.mp hw)
      have hnot : w ∉ nativeUpperSphere := hw
      simp only [Set.indicator_of_notMem hnot, hz]
  have hw : c =ᵐ[σ.restrict nativeUpperSphere] (fun w => z (nativeSphereProject w)) := by
    filter_upwards [ae_restrict_mem nativeUpperSphere_measurable] with w hw
    change ENNReal.ofReal (w.val 2) = ENNReal.ofReal (hemisphereLift (nativeSphereProject w) 2)
    rw [nativeSphere_projected_height w hw]
  have hzmeas : Measurable z := by
    dsimp [z]
    fun_prop
  have hinvmeas : Measurable invz := by
    dsimp [invz]
    fun_prop
  have hprod : (invz * z) =ᵐ[projectedCosineMeasure] (1 : ProjectedHemisphere → ENNReal) := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with q hq
    have hqn : ‖q‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hq
    have hp := hemisphereLift_height_pos q hqn
    change ENNReal.ofReal (1 / hemisphereLift q 2) * ENNReal.ofReal (hemisphereLift q 2) = 1
    rw [← ENNReal.ofReal_mul (div_nonneg zero_le_one hp.le)]
    have hcancel : (1 / hemisphereLift q 2) * hemisphereLift q 2 = (1 : ℝ) := by field_simp
    rw [hcancel, ENNReal.ofReal_one]
  change Measure.map nativeSphereProject (σ.withDensity c) = projectedCosineMeasure
  calc
    _ = Measure.map nativeSphereProject ((σ.restrict nativeUpperSphere).withDensity c) := by
      congr 1
      calc
        σ.withDensity c = σ.withDensity (nativeUpperSphere.indicator c) := congrArg σ.withDensity hc
        _ = (σ.restrict nativeUpperSphere).withDensity c := withDensity_indicator nativeUpperSphere_measurable c
    _ = Measure.map nativeSphereProject ((σ.restrict nativeUpperSphere).withDensity
          (fun w => z (nativeSphereProject w))) := by rw [withDensity_congr_ae hw]
    _ = (Measure.map nativeSphereProject (σ.restrict nativeUpperSphere)).withDensity z :=
      projection_map_pullback_density _ _ nativeSphereProject_measurable _ hzmeas
    _ = (projectedCosineMeasure.withDensity invz).withDensity z := by
      rw [nativeSphereProject_surface_density]
    _ = projectedCosineMeasure.withDensity (invz * z) :=
      (withDensity_mul projectedCosineMeasure hinvmeas hzmeas).symm
    _ = projectedCosineMeasure := by rw [withDensity_congr_ae hprod, withDensity_one]

theorem canonicalProjectedCosineMeasure_eq_native :
    canonicalProjectedCosineMeasure = Measure.map nativeSphereProject
      ((volume : Measure Position3).toSphere.withDensity (fun w => ENNReal.ofReal (w.val 2))) := by
  have hc : Measurable (fun w : UnitDirection => ENNReal.ofReal (w.val 2)) := by fun_prop
  have hp : Measurable (fun w : UnitDirection => hemisphereProject w.val) :=
    (hemisphereProject_continuous.comp continuous_subtype_val).measurable
  unfold canonicalProjectedCosineMeasure canonicalSolidAngle
  rw [← projection_map_pullback_density _ directionOfSphere directionOfSphere_measurable _ hc,
    Measure.map_map hp directionOfSphere_measurable]
  rfl

/-- The missing sphere-to-disk bridge, for the actual canonical solid-angle measure. -/
theorem canonicalProjectedCosineMeasure_eq_disk :
    canonicalProjectedCosineMeasure = projectedCosineMeasure := by
  rw [canonicalProjectedCosineMeasure_eq_native, nativeSphereProject_cosine_measure]

/-- Physical normalization now directly on canonical S² cosine-weighted solid angle. -/
theorem lambertian_canonical_sphere (ρ : ℝ) :
    (∫ _w : UnitDirection, lambertianBRDF ρ ∂canonicalSolidAngle.withDensity
      (fun w => ENNReal.ofReal (w.val 2))) = ρ := by
  have hp : Measurable (fun w : UnitDirection => hemisphereProject w.val) :=
    (hemisphereProject_continuous.comp continuous_subtype_val).measurable
  have hm := congrArg (fun ν : Measure ProjectedHemisphere => ν Set.univ) canonicalProjectedCosineMeasure_eq_disk
  unfold canonicalProjectedCosineMeasure at hm
  rw [Measure.map_apply hp MeasurableSet.univ, Set.preimage_univ, projectedCosineMeasure_mass] at hm
  rw [integral_const]
  simp only [Measure.real, hm, ENNReal.toReal_ofReal Real.pi_pos.le, smul_eq_mul]
  unfold lambertianBRDF
  field_simp
end GlobalLightfieldTheory
