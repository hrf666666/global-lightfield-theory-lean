module
public import GlobalLightfieldTheory.Physical.HemisphereMeasure
@[expose] public section
noncomputable section
open MeasureTheory Set
namespace GlobalLightfieldTheory

def hemisphereConeSlice (A : Set ProjectedHemisphere) : Set Position3 :=
  {p | hemisphereProject p ∈ A ∧ p 2 ∈ Ioo (0 : ℝ) 1}

theorem hemisphereConeSlice_measurable {A : Set ProjectedHemisphere} (hA : MeasurableSet A) :
    MeasurableSet (hemisphereConeSlice A) :=
  (hA.preimage hemisphereProject_continuous.measurable).inter
    (measurableSet_Ioo.preimage (by fun_prop))

theorem hemisphereConeSlice_split (A : Set ProjectedHemisphere) (qr : ProjectedHemisphere × ℝ) :
    hemisphereCoordinateSplit.symm qr ∈ hemisphereConeSlice A ↔ qr ∈ A ×ˢ Ioo (0 : ℝ) 1 := by
  have hq := congrArg Prod.fst (hemisphereCoordinateSplit.apply_symm_apply qr)
  have hr := congrArg Prod.snd (hemisphereCoordinateSplit.apply_symm_apply qr)
  rw [hemisphereCoordinateSplit_apply] at hq hr
  change hemisphereProject (hemisphereCoordinateSplit.symm qr) = qr.1 at hq
  change (hemisphereCoordinateSplit.symm qr) 2 = qr.2 at hr
  change hemisphereProject (hemisphereCoordinateSplit.symm qr) ∈ A ∧
    (hemisphereCoordinateSplit.symm qr) 2 ∈ Ioo (0 : ℝ) 1 ↔ _
  rw [hq, hr]
  rfl

theorem hemisphereConeHeight_split (q : ProjectedHemisphere) (r : ℝ) :
    hemisphereConeHeight (hemisphereCoordinateSplit.symm (q, r)) = hemisphereLift q 2 := by
  rw [hemisphereCoordinateSplit_symm]
  change Real.sqrt (1 - q 0 ^ 2 - q 1 ^ 2) = Real.sqrt (1 - ‖q‖ ^ 2)
  congr 1
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [Fin.sum_univ_succ]
  ring

theorem hemisphereConeDensity_split (q : ProjectedHemisphere) (r : ℝ) :
    ENNReal.ofReal ((hemisphereCoordinateSplit.symm (q, r)) 2 ^ 2 /
      hemisphereConeHeight (hemisphereCoordinateSplit.symm (q, r))) =
      ENNReal.ofReal (1 / hemisphereLift q 2) * ENNReal.ofReal (r ^ 2) := by
  rw [hemisphereConeHeight_split, hemisphereCoordinateSplit_symm]
  change ENNReal.ofReal (r ^ 2 / hemisphereLift q 2) = _
  rw [← ENNReal.ofReal_mul (by apply div_nonneg zero_le_one; exact Real.sqrt_nonneg _)]
  congr 1
  simp [div_eq_mul_inv, mul_comm]

/-- Exact separation of the radial Jacobian and surface graph density. -/
theorem hemisphereConeSlice_lintegral {A : Set ProjectedHemisphere} (hA : MeasurableSet A) :
    (∫⁻ p in hemisphereConeSlice A, ENNReal.ofReal (p 2 ^ 2 / hemisphereConeHeight p)) =
      ENNReal.ofReal (1 / 3 : ℝ) * ∫⁻ q in A, ENNReal.ofReal (1 / hemisphereLift q 2) := by
  let density : Position3 → ENNReal := fun p => ENNReal.ofReal (p 2 ^ 2 / hemisphereConeHeight p)
  have he : MeasurePreserving hemisphereCoordinateSplit.symm
      (volume : Measure (ProjectedHemisphere × ℝ)) volume := hemisphereCoordinateSplit_volume.symm
  have hcomp := he.lintegral_comp_emb hemisphereCoordinateSplit.symm.measurableEmbedding
    ((hemisphereConeSlice A).indicator density)
  have hf : (fun qr : ProjectedHemisphere × ℝ =>
      (hemisphereConeSlice A).indicator density (hemisphereCoordinateSplit.symm qr)) =
      (A ×ˢ Ioo (0 : ℝ) 1).indicator
        (fun qr => ENNReal.ofReal (1 / hemisphereLift qr.1 2) * ENNReal.ofReal (qr.2 ^ 2)) := by
    funext qr
    by_cases hp : qr ∈ A ×ˢ Ioo (0 : ℝ) 1
    · have hs := (hemisphereConeSlice_split A qr).mpr hp
      simp only [Set.indicator_of_mem hs, Set.indicator_of_mem hp]
      exact hemisphereConeDensity_split qr.1 qr.2
    · have hs : hemisphereCoordinateSplit.symm qr ∉ hemisphereConeSlice A := by
        exact fun h => hp ((hemisphereConeSlice_split A qr).mp h)
      simp only [Set.indicator_of_notMem hs, Set.indicator_of_notMem hp]
  have hg : Measurable (fun q : ProjectedHemisphere => ENNReal.ofReal (1 / hemisphereLift q 2)) := by
    simp only [hemisphereLift_z]
    fun_prop
  have hr : Measurable (fun r : ℝ => ENNReal.ofReal (r ^ 2)) := by fun_prop
  rw [← lintegral_indicator (hemisphereConeSlice_measurable hA), ← hcomp, hf,
    lintegral_indicator (hA.prod measurableSet_Ioo), Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod_mul hg.aemeasurable hr.aemeasurable, hemisphere_radial_moment, mul_comm]
end GlobalLightfieldTheory
