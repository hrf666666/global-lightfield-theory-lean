module
public import GlobalLightfieldTheory.Identifiability.Nonlinear
public import GlobalLightfieldTheory.Identifiability.Stability
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
@[expose] public section
noncomputable section
namespace GlobalLightfieldTheory

/-- A genuinely nonlinear global inverse example, not a scene or empirical benchmark. -/
def cubicObservation (x : ℝ) : ℝ := x + x ^ 3

theorem cubicObservation_stability (x y : ℝ) : dist x y ≤ dist (cubicObservation x) (cubicObservation y) := by
  have ordered : ∀ a b : ℝ, a ≤ b → b - a ≤ cubicObservation b - cubicObservation a := by
    intro a b hab
    have hq : 0 ≤ b ^ 2 + a * b + a ^ 2 := by nlinarith [sq_nonneg (a + b), sq_nonneg a, sq_nonneg b]
    have hm := mul_nonneg (sub_nonneg.mpr hab) hq
    dsimp [cubicObservation]
    nlinarith
  rcases le_total x y with hxy | hyx
  · have hd := ordered x y hxy
    have hF : cubicObservation x ≤ cubicObservation y := by linarith
    simpa [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxy),
      abs_of_nonpos (sub_nonpos.mpr hF)] using hd
  · have hd := ordered y x hyx
    have hF : cubicObservation y ≤ cubicObservation x := by linarith
    simpa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hyx),
      abs_of_nonneg (sub_nonneg.mpr hF)] using hd

theorem cubicObservation_fiberConstant : FiberConstant cubicObservation id := by
  intro x y h
  have hd := cubicObservation_stability x y
  rw [h, dist_self] at hd
  exact dist_le_zero.mp hd

theorem cubicObservation_has_stable_decoder :
    ∃ D : ℝ → ℝ, (∀ x, D (cubicObservation x) = x) ∧
      ∀ a ∈ Set.range cubicObservation, ∀ b ∈ Set.range cubicObservation,
        dist (D a) (D b) ≤ dist a b := by
  refine ⟨fiberDecoder cubicObservation id, ?_, ?_⟩
  · exact fiberDecoder_apply cubicObservation id cubicObservation_fiberConstant
  · intro a ha b hb
    simpa only [one_mul] using decoder_stable_on_range cubicObservation id 1
      cubicObservation_fiberConstant (by intro x y; simpa using cubicObservation_stability x y) ha hb

end GlobalLightfieldTheory
