module
public import GlobalLightfieldTheory.Physical.HemisphereGeometry
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.FieldSimp
@[expose] public section
noncomputable section
namespace GlobalLightfieldTheory

def hemisphereConeDomain : Set Position3 :=
  {p | p 0 ^ 2 + p 1 ^ 2 < 1 ∧ 0 < p 2 ∧ p 2 < 1}
def upperOpenUnitBall : Set Position3 := {v | ‖v‖ < 1 ∧ 0 < v 2}
def hemisphereConeHeight (p : Position3) : ℝ := Real.sqrt (1 - p 0 ^ 2 - p 1 ^ 2)
def hemisphereConeMap (p : Position3) : Position3 :=
  WithLp.toLp 2 ![p 2 * p 0, p 2 * p 1, p 2 * hemisphereConeHeight p]
def hemisphereConeInverse (v : Position3) : Position3 :=
  WithLp.toLp 2 ![v 0 / ‖v‖, v 1 / ‖v‖, ‖v‖]

theorem hemisphereConeMap_eq_radial (p : Position3) :
    hemisphereConeMap p = p 2 • hemisphereLift (hemisphereProject p) := by
  ext i
  fin_cases i
  · rfl
  · rfl
  · have hh : 1 - p 0 ^ 2 - p 1 ^ 2 = 1 - ‖hemisphereProject p‖ ^ 2 := by
      simp [EuclideanSpace.real_norm_sq_eq, hemisphereProject, Fin.sum_univ_succ]
      ring
    exact congrArg (fun t : ℝ => p 2 * Real.sqrt t) hh

theorem hemisphereCone_domain_project (p : Position3) (hp : p ∈ hemisphereConeDomain) :
    ‖hemisphereProject p‖ < 1 := by
  apply (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mp
  simpa [EuclideanSpace.real_norm_sq_eq, hemisphereProject, Fin.sum_univ_succ] using hp.1

theorem hemisphereConeMap_norm (p : Position3) (hp : p ∈ hemisphereConeDomain) :
    ‖hemisphereConeMap p‖ = p 2 := by
  rw [hemisphereConeMap_eq_radial, norm_smul, Real.norm_eq_abs,
    abs_of_pos hp.2.1, hemisphereLift_norm _ (hemisphereCone_domain_project p hp), mul_one]

theorem hemisphereConeMap_mapsTo : Set.MapsTo hemisphereConeMap hemisphereConeDomain upperOpenUnitBall := by
  intro p hp
  constructor
  · rw [hemisphereConeMap_norm p hp]
    exact hp.2.2
  · change 0 < p 2 * Real.sqrt (1 - p 0 ^ 2 - p 1 ^ 2)
    apply mul_pos hp.2.1
    apply Real.sqrt_pos.mpr
    dsimp [hemisphereConeDomain] at hp
    linarith [hp.1]

theorem hemisphereConeMap_injective : Set.InjOn hemisphereConeMap hemisphereConeDomain := by
  intro p hp q hq hpq
  have hr := congrArg norm hpq
  rw [hemisphereConeMap_norm p hp, hemisphereConeMap_norm q hq] at hr
  have hx := congrArg (fun v : Position3 => v 0) hpq
  have hy := congrArg (fun v : Position3 => v 1) hpq
  change p 2 * p 0 = q 2 * q 0 at hx
  change p 2 * p 1 = q 2 * q 1 at hy
  rw [← hr] at hx hy
  ext i
  fin_cases i
  · exact mul_left_cancel₀ hp.2.1.ne' hx
  · exact mul_left_cancel₀ hp.2.1.ne' hy
  · exact hr

theorem upperOpenUnitBall_norm_pos (v : Position3) (hv : v ∈ upperOpenUnitBall) : 0 < ‖v‖ := by
  apply norm_pos_iff.mpr
  intro hzero
  have : v 2 = 0 := congrArg (fun w : Position3 => w 2) hzero
  linarith [hv.2]

theorem hemisphereConeInverse_mem (v : Position3) (hv : v ∈ upperOpenUnitBall) :
    hemisphereConeInverse v ∈ hemisphereConeDomain := by
  have hr := upperOpenUnitBall_norm_pos v hv
  have hs : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
    simpa [Fin.sum_univ_succ, add_assoc] using EuclideanSpace.real_norm_sq_eq v
  refine ⟨?_, hr, hv.1⟩
  change (v 0 / ‖v‖) ^ 2 + (v 1 / ‖v‖) ^ 2 < 1
  rw [div_pow, div_pow, ← add_div]
  apply (div_lt_one (sq_pos_of_pos hr)).mpr
  nlinarith [sq_pos_of_pos hv.2]

theorem hemisphereConeMap_right_inverse (v : Position3) (hv : v ∈ upperOpenUnitBall) :
    hemisphereConeMap (hemisphereConeInverse v) = v := by
  have hr := upperOpenUnitBall_norm_pos v hv
  have hs : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
    simpa [Fin.sum_univ_succ, add_assoc] using EuclideanSpace.real_norm_sq_eq v
  have hrad : 1 - (v 0 / ‖v‖) ^ 2 - (v 1 / ‖v‖) ^ 2 = (v 2 / ‖v‖) ^ 2 := by
    field_simp
    nlinarith
  ext i
  fin_cases i
  · change ‖v‖ * (v 0 / ‖v‖) = v 0
    field_simp
  · change ‖v‖ * (v 1 / ‖v‖) = v 1
    field_simp
  · change ‖v‖ * Real.sqrt (1 - (v 0 / ‖v‖) ^ 2 - (v 1 / ‖v‖) ^ 2) = v 2
    rw [hrad, Real.sqrt_sq (div_pos hv.2 hr).le]
    field_simp

theorem hemisphereConeMap_image : hemisphereConeMap '' hemisphereConeDomain = upperOpenUnitBall := by
  apply Set.Subset.antisymm
  · rintro v ⟨p, hp, rfl⟩
    exact hemisphereConeMap_mapsTo hp
  · intro v hv
    exact ⟨hemisphereConeInverse v, hemisphereConeInverse_mem v hv, hemisphereConeMap_right_inverse v hv⟩
end GlobalLightfieldTheory
