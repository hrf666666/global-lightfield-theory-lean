module
public import GlobalLightfieldTheory.Physical.CanonicalField
public import GlobalLightfieldTheory.Physical.Lambertian
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
@[expose] public section
noncomputable section
namespace GlobalLightfieldTheory

/-- Upper-hemisphere graph over the projected unit disk. -/
def hemisphereLift (q : ProjectedHemisphere) : Position3 :=
  WithLp.toLp 2 ![q 0, q 1, Real.sqrt (1 - ‖q‖ ^ 2)]

def hemisphereProject (w : Position3) : ProjectedHemisphere := WithLp.toLp 2 ![w 0, w 1]

@[simp] theorem hemisphereLift_x (q : ProjectedHemisphere) : hemisphereLift q 0 = q 0 := rfl
@[simp] theorem hemisphereLift_y (q : ProjectedHemisphere) : hemisphereLift q 1 = q 1 := rfl
@[simp] theorem hemisphereLift_z (q : ProjectedHemisphere) :
    hemisphereLift q 2 = Real.sqrt (1 - ‖q‖ ^ 2) := rfl

theorem disk_height_positive (q : ProjectedHemisphere) (hq : ‖q‖ < 1) :
    0 < 1 - ‖q‖ ^ 2 := by
  have hsq : ‖q‖ ^ 2 < (1 : ℝ) ^ 2 := (sq_lt_sq₀ (norm_nonneg q) zero_le_one).mpr hq
  nlinarith

theorem hemisphereLift_height_pos (q : ProjectedHemisphere) (hq : ‖q‖ < 1) :
    0 < hemisphereLift q 2 := Real.sqrt_pos.mpr (disk_height_positive q hq)

theorem hemisphereLift_norm (q : ProjectedHemisphere) (hq : ‖q‖ < 1) :
    ‖hemisphereLift q‖ = 1 := by
  have hqnorm : ‖q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 := by
    simpa [Fin.sum_univ_succ] using EuclideanSpace.real_norm_sq_eq q
  have hnorm : ‖hemisphereLift q‖ ^ 2 = (1 : ℝ) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [hemisphereLift, Fin.sum_univ_succ, Real.sq_sqrt (disk_height_positive q hq).le]
    nlinarith
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hnorm

@[simp] theorem hemisphereProject_lift (q : ProjectedHemisphere) :
    hemisphereProject (hemisphereLift q) = q := by
  ext i
  fin_cases i <;> rfl

theorem hemisphereProject_norm_sq (w : Position3) :
    ‖hemisphereProject w‖ ^ 2 + w 2 ^ 2 = ‖w‖ ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq, hemisphereProject, Fin.sum_univ_succ]
  ring

theorem hemisphereProject_in_disk (w : Position3) (hw : ‖w‖ = 1) (hz : 0 < w 2) :
    ‖hemisphereProject w‖ < 1 := by
  have h := hemisphereProject_norm_sq w
  rw [hw] at h
  have hsq : ‖hemisphereProject w‖ ^ 2 < (1 : ℝ) ^ 2 := by nlinarith [sq_pos_of_pos hz]
  exact (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mp hsq

theorem hemisphereLift_project (w : Position3) (hw : ‖w‖ = 1) (hz : 0 < w 2) :
    hemisphereLift (hemisphereProject w) = w := by
  have h := hemisphereProject_norm_sq w
  rw [hw] at h
  have hrad : 1 - ‖hemisphereProject w‖ ^ 2 = w 2 ^ 2 := by nlinarith
  ext i
  fin_cases i
  · rfl
  · rfl
  · simp [hemisphereLift, hrad, Real.sqrt_sq hz.le]

abbrev OpenUnitDisk := {q : ProjectedHemisphere // ‖q‖ < 1}
abbrev UpperUnitHemisphere := {w : UnitDirection // 0 < w.val 2}

/-- An actual bijective graph chart; the subsequent measure proof must preserve
its Jacobian rather than assigning a new angular measure by definition. -/
def hemisphereGraphEquiv : OpenUnitDisk ≃ UpperUnitHemisphere where
  toFun q := ⟨⟨hemisphereLift q, hemisphereLift_norm q q.property⟩,
    hemisphereLift_height_pos q q.property⟩
  invFun w := ⟨hemisphereProject w.val.val,
    hemisphereProject_in_disk w.val.val w.val.property w.property⟩
  left_inv q := by apply Subtype.ext; exact hemisphereProject_lift q
  right_inv w := by apply Subtype.ext; apply Subtype.ext; exact hemisphereLift_project _ w.val.property w.property

theorem hemisphereLift_continuous : Continuous hemisphereLift := by
  unfold hemisphereLift
  fun_prop

theorem hemisphereProject_continuous : Continuous hemisphereProject := by
  unfold hemisphereProject
  fun_prop

def hemisphereGraphHomeomorph : OpenUnitDisk ≃ₜ UpperUnitHemisphere where
  toEquiv := hemisphereGraphEquiv
  continuous_toFun := ((hemisphereLift_continuous.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  continuous_invFun := (hemisphereProject_continuous.comp
    (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _

end GlobalLightfieldTheory
