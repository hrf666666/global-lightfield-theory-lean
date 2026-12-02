module
public import GlobalLightfieldTheory.Analysis.Bridge
public import GlobalLightfieldTheory.Physical.Receiver
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
@[expose] public section
namespace GlobalLightfieldTheory

theorem coherent_intensity_difference_bound (a b : ℂ) :
    |Complex.normSq a - Complex.normSq b| ≤ (‖a‖ + ‖b‖) * ‖a - b‖ := by
  have he : |Complex.normSq a - Complex.normSq b| = (‖a‖ + ‖b‖) * |‖a‖ - ‖b‖| := by
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    calc
      |‖a‖ ^ 2 - ‖b‖ ^ 2| = |(‖a‖ + ‖b‖) * (‖a‖ - ‖b‖)| := by congr 1; ring
      _ = (‖a‖ + ‖b‖) * |‖a‖ - ‖b‖| := by
        rw [abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  rw [he]
  exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le a b)
    (add_nonneg (norm_nonneg _) (norm_nonneg _))

/-- Quadratic coherent pixels need an amplitude factor in the field-to-data bound. -/
theorem coherent_receiver_error_of_residual {X Y : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup Y] [NormedSpace ℂ X] [NormedSpace ℂ Y]
    (A : X →L[ℂ] Y) (M : CoherentPixel X) (C ε : ℝ) (hC : 0 ≤ C)
    (hstable : ResidualStable A C) (u v : X) (source : Y)
    (hexact : A u = source) (hresidual : ‖A v - source‖ ≤ ε) :
    |M.intensity u - M.intensity v| ≤
      (‖M.amplitude u‖ + ‖M.amplitude v‖) * (‖M.amplitude‖ * (C * ε)) := by
  apply (coherent_intensity_difference_bound (M.amplitude u) (M.amplitude v)).trans
  exact mul_le_mul_of_nonneg_left
    (receiver_error_of_residual A M.amplitude C ε hC hstable u v source hexact hresidual)
    (add_nonneg (norm_nonneg _) (norm_nonneg _))

/-- Exact counterexample to replacing coherent intensity by an additive ray-intensity sum. -/
theorem coherent_intensity_not_additive :
    Complex.normSq ((1 : ℂ) + (-1)) ≠ Complex.normSq (1 : ℂ) + Complex.normSq (-1 : ℂ) := by
  norm_num
end GlobalLightfieldTheory
