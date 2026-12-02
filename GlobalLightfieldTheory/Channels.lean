module
public import GlobalLightfieldTheory.Identifiability
public import Mathlib.Algebra.Module.LinearMap.Prod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section
/-!
# Combined channels and a partial-gain counterexample

The paired channel is an algebraic product of two linear observations.  The
results below distinguish removing a particular old-dark direction from
eliminating every target-relevant dark direction.
-/
namespace GlobalLightfieldTheory

section Combined

variable {R V Y Z : Type*}
variable [Ring R] [AddCommGroup V] [Module R V]
variable [AddCommGroup Y] [Module R Y]
variable [AddCommGroup Z] [Module R Z]

/-- Pair an old observation with an added channel. -/
def combined (old : V →ₗ[R] Y) (added : V →ₗ[R] Z) : V →ₗ[R] Y × Z :=
  { toFun := fun v => (old v, added v)
    map_add' := by
      intro u v
      ext <;> simp
    map_smul' := by
      intro a v
      ext <;> simp }

/-- The dark space of the paired channel is the intersection of the old dark spaces. -/
theorem kernel_combined (old : V →ₗ[R] Y) (added : V →ₗ[R] Z) :
    kernel (combined old added) = kernel old ∩ kernel added := by
  ext v
  change (old v, added v) = (0, 0) ↔ old v = 0 ∧ added v = 0
  constructor
  · intro h
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  · rintro ⟨hOld, hAdded⟩
    exact Prod.ext hOld hAdded

/--
A new channel removes the exhibited old-dark direction when it sees it.  This
is only a partial channel-gain statement, not a full identifiability claim.
-/
theorem partial_channel_gain
    (old : V →ₗ[R] Y) (added : V →ₗ[R] Z) (v : V)
    (hOld : old v = 0) (hAdded : added v ≠ 0) :
    v ∈ kernel old ∧ v ∉ kernel (combined old added) := by
  constructor
  · exact hOld
  · intro hCombined
    have hAddedZero : added v = 0 := congrArg Prod.snd hCombined
    exact hAdded hAddedZero

end Combined

section Counterexample

/-- The zero linear observation on a real two-coordinate state. -/
def zeroObservation : (ℝ × ℝ) →ₗ[ℝ] ℝ :=
  { toFun := fun _ => 0
    map_add' := by intro u v; simp
    map_smul' := by intro a v; simp }

/-- The first-coordinate channel. -/
def firstCoordinate : (ℝ × ℝ) →ₗ[ℝ] ℝ :=
  { toFun := fun v => v.1
    map_add' := by intro u v; simp
    map_smul' := by intro a v; simp }

/-- A target that depends on both coordinates. -/
def coordinateSum : (ℝ × ℝ) →ₗ[ℝ] ℝ :=
  { toFun := fun v => v.1 + v.2
    map_add' := by intro u v; simp [add_left_comm, add_comm]
    map_smul' := by intro a v; simp [mul_add] }

/--
Concrete counterexample: the added channel detects one old-dark,
target-relevant direction, but another target-relevant direction remains dark.
Thus partial channel gain does not imply overall target identifiability.
-/
theorem partial_gain_not_full_identifiability :
    ∃ old added target : (ℝ × ℝ) →ₗ[ℝ] ℝ,
      (∃ v, old v = 0 ∧ added v ≠ 0 ∧ target v ≠ 0) ∧
      ¬ KernelIncluded (combined old added) target := by
  let old : (ℝ × ℝ) →ₗ[ℝ] ℝ := zeroObservation
  let added : (ℝ × ℝ) →ₗ[ℝ] ℝ := firstCoordinate
  let target : (ℝ × ℝ) →ₗ[ℝ] ℝ := coordinateSum
  let v : ℝ × ℝ := (1, 0)
  let w : ℝ × ℝ := (0, 1)
  refine ⟨old, added, target, ?_, ?_⟩
  · refine ⟨v, ?_, ?_, ?_⟩ <;> norm_num [old, added, target, v, zeroObservation,
      firstCoordinate, coordinateSum]
  · intro h
    have hCombined : combined old added w = 0 := by
      simp [combined, old, added, w, zeroObservation, firstCoordinate]
    have hTarget : target w = 0 := h w hCombined
    norm_num [target, w, coordinateSum] at hTarget

end Counterexample

end GlobalLightfieldTheory


