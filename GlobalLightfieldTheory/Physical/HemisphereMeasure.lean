module
public import GlobalLightfieldTheory.Physical.HemisphereJacobian
public import GlobalLightfieldTheory.Physical.HemisphereCoordinates
public import Mathlib.MeasureTheory.Integral.Prod
@[expose] public section
noncomputable section
open MeasureTheory Set
namespace GlobalLightfieldTheory

theorem hemisphereConeDomain_open : IsOpen hemisphereConeDomain := by
  have hxy : Continuous (fun p : Position3 => p 0 ^ 2 + p 1 ^ 2) := by fun_prop
  have hr : Continuous (fun p : Position3 => p 2) := by fun_prop
  exact (isOpen_lt hxy continuous_const).inter
    ((isOpen_lt continuous_const hr).inter (isOpen_lt hr continuous_const))

/-- The full three-dimensional Jacobian change of measure for the upper cone chart. -/
theorem hemisphereCone_changeOfMeasure :
    Measure.map hemisphereConeMap
      ((volume.restrict hemisphereConeDomain).withDensity
        (fun p => ENNReal.ofReal (p 2 ^ 2 / hemisphereConeHeight p))) =
    volume.restrict upperOpenUnitBall := by
  have hs := hemisphereConeDomain_open.measurableSet
  have hm := map_withDensity_abs_det_fderiv_eq_addHaar (volume : Measure Position3)
    (f := hemisphereConeMap) (f' := hemisphereConeDerivative) hs.nullMeasurableSet
    (fun p hp => (hemisphereCone_hasFDerivAt p hp).hasFDerivWithinAt)
    hemisphereConeMap_injective
  rw [hemisphereConeMap_image] at hm
  have hd : (fun p => ENNReal.ofReal |(hemisphereConeDerivative p).det|) =ᵐ[volume.restrict hemisphereConeDomain]
      (fun p => ENNReal.ofReal (p 2 ^ 2 / hemisphereConeHeight p)) := by
    filter_upwards [ae_restrict_mem hs] with p hp
    rw [hemisphereConeDerivative_det p hp,
      abs_of_nonneg (div_nonneg (sq_nonneg _) (hemisphereConeHeight_pos p hp).le)]
  rw [withDensity_congr_ae hd] at hm
  exact hm

/-- The same change-of-volume statement on arbitrary measurable chart subsets. -/
theorem hemisphereCone_measure_image (s : Set Position3) (hs : MeasurableSet s)
    (hsub : s ⊆ hemisphereConeDomain) :
    volume (hemisphereConeMap '' s) =
      ∫⁻ p in s, ENNReal.ofReal (p 2 ^ 2 / hemisphereConeHeight p) := by
  have hm := lintegral_abs_det_fderiv_eq_addHaar_image (volume : Measure Position3)
    (f := hemisphereConeMap) (f' := hemisphereConeDerivative) hs
    (fun p hp => (hemisphereCone_hasFDerivAt p (hsub hp)).hasFDerivWithinAt)
    (hemisphereConeMap_injective.mono hsub)
  rw [← hm]
  apply setLIntegral_congr_fun hs
  intro p hp
  change ENNReal.ofReal |(hemisphereConeDerivative p).det| = ENNReal.ofReal (p 2 ^ 2 / hemisphereConeHeight p)
  rw [hemisphereConeDerivative_det p (hsub hp),
    abs_of_nonneg (div_nonneg (sq_nonneg _) (hemisphereConeHeight_pos p (hsub hp)).le)]

/-- The radial factor is computed from the already-proved polar measure, not postulated. -/
theorem hemisphere_radial_moment :
    (∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ 2)) = ENNReal.ofReal (1 / 3 : ℝ) := by
  have h := Measure.volumeIoiPow_apply_Iio 2 (⟨1, by norm_num⟩ : Ioi (0 : ℝ))
  rw [Measure.volumeIoiPow, withDensity_apply _ measurableSet_Iio,
    setLIntegral_subtype measurableSet_Ioi _ (fun r : ℝ => ENNReal.ofReal (r ^ 2)),
    image_subtype_val_Ioi_Iio] at h
  norm_num at h ⊢
  exact h

/-- Cosine-weighted solid angle projected onto the detector tangent disk.
The desired equality to projectedCosineMeasure is a theorem obligation, not this definition. -/
def canonicalProjectedCosineMeasure : Measure ProjectedHemisphere :=
  (canonicalSolidAngle.withDensity (fun w => ENNReal.ofReal (w.val 2))).map
    (fun w => hemisphereProject w.val)
end GlobalLightfieldTheory
