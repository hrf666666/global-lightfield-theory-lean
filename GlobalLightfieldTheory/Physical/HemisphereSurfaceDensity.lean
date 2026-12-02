module
public import GlobalLightfieldTheory.Physical.HemisphereConeIntegration
@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Pointwise
namespace GlobalLightfieldTheory

abbrev NativeSphere3 := Metric.sphere (0 : Position3) 1

def nativeProjectedCap (A : Set ProjectedHemisphere) : Set NativeSphere3 :=
  {w | 0 < w.val 2 ∧ hemisphereProject w.val ∈ A}

theorem nativeProjectedCap_measurable {A : Set ProjectedHemisphere} (hA : MeasurableSet A) :
    MeasurableSet (nativeProjectedCap A) := by
  have hz : Continuous (fun w : NativeSphere3 => w.val 2) := by fun_prop
  exact (isOpen_lt continuous_const hz).measurableSet.inter
    (hA.preimage (hemisphereProject_continuous.comp continuous_subtype_val).measurable)

theorem hemisphereConeSlice_subset {A : Set ProjectedHemisphere}
    (hA : A ⊆ Metric.ball 0 1) : hemisphereConeSlice A ⊆ hemisphereConeDomain := by
  intro p hp
  refine ⟨?_, hp.2⟩
  have hq : ‖hemisphereProject p‖ < 1 := by
    simpa only [Metric.mem_ball, dist_zero_right] using hA hp.1
  have hsq : ‖hemisphereProject p‖ ^ 2 < (1 : ℝ) ^ 2 :=
    (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mpr hq
  simpa [EuclideanSpace.real_norm_sq_eq, hemisphereProject, Fin.sum_univ_succ] using hsq

theorem hemisphereConeSlice_image (A : Set ProjectedHemisphere) :
    hemisphereConeMap '' hemisphereConeSlice A = Ioo (0 : ℝ) 1 • hemisphereLift '' A := by
  ext v
  constructor
  · rintro ⟨p, hp, rfl⟩
    change ∃ r ∈ Ioo (0 : ℝ) 1, ∃ w ∈ hemisphereLift '' A, r • w = hemisphereConeMap p
    exact ⟨p 2, hp.2, hemisphereLift (hemisphereProject p), ⟨hemisphereProject p, hp.1, rfl⟩,
      (hemisphereConeMap_eq_radial p).symm⟩
  · rintro ⟨r, hr, w, ⟨q, hq, rfl⟩, rfl⟩
    let p : Position3 := WithLp.toLp 2 ![q 0, q 1, r]
    have hproj : hemisphereProject p = q := by
      ext i
      fin_cases i <;> rfl
    refine ⟨p, ⟨by rw [hproj]; exact hq, hr⟩, ?_⟩
    rw [hemisphereConeMap_eq_radial, hproj]
    rfl

theorem hemisphereLift_image_nativeCap {A : Set ProjectedHemisphere}
    (hA : A ⊆ Metric.ball 0 1) :
    hemisphereLift '' A = (Subtype.val : NativeSphere3 → Position3) '' nativeProjectedCap A := by
  ext v
  constructor
  · rintro ⟨q, hq, rfl⟩
    have hqn : ‖q‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hA hq
    refine ⟨⟨hemisphereLift q, ?_⟩, ?_, rfl⟩
    · simpa only [Metric.mem_sphere, dist_zero_right] using hemisphereLift_norm q hqn
    · exact ⟨hemisphereLift_height_pos q hqn, by simpa only [hemisphereProject_lift] using hq⟩
  · rintro ⟨w, ⟨hz, hq⟩, rfl⟩
    refine ⟨hemisphereProject w.val, hq, ?_⟩
    apply hemisphereLift_project w.val
    · simpa only [Metric.mem_sphere, dist_zero_right] using w.property
    · exact hz

/-- Standard solid angle, projected onto the upper chart, has density 1/z.
This follows from its three-dimensional Haar definition and the derived Jacobian. -/
theorem nativeProjectedCap_measure {A : Set ProjectedHemisphere}
    (hA : MeasurableSet A) (hsub : A ⊆ Metric.ball 0 1) :
    (volume : Measure Position3).toSphere (nativeProjectedCap A) =
      ∫⁻ q in A, ENNReal.ofReal (1 / hemisphereLift q 2) := by
  have hdim : Module.finrank ℝ Position3 = 3 := by simp [Position3]
  have hcap : (volume : Measure Position3).toSphere (nativeProjectedCap A) =
      ((3 : ℕ) : ENNReal) * volume (hemisphereConeMap '' hemisphereConeSlice A) := by
    rw [Measure.toSphere_apply' _ (nativeProjectedCap_measurable hA), hdim,
      ← hemisphereLift_image_nativeCap hsub, ← hemisphereConeSlice_image A]
  rw [hcap, hemisphereCone_measure_image (hemisphereConeSlice A)
      (hemisphereConeSlice_measurable hA) (hemisphereConeSlice_subset hsub),
    hemisphereConeSlice_lintegral hA, ← mul_assoc]
  have hc : ((3 : ℕ) : ENNReal) * ENNReal.ofReal (1 / 3 : ℝ) = 1 := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_one]
    congr 1
    norm_num
  rw [hc, one_mul]
end GlobalLightfieldTheory
