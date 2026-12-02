module
public import GlobalLightfieldTheory.Identifiability.Stability
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Linarith
@[expose] public section
noncomputable section
namespace GlobalLightfieldTheory

/-- Stability/coercivity of a PDE operator on its chosen normed graph domain.
For Maxwell, boundary conditions and constitutive assumptions must justify this bound. -/
def ResidualStable {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedSpace ℂ X] [NormedSpace ℂ Y] (A : X →L[ℂ] Y) (C : ℝ) : Prop :=
  ∀ w, ‖w‖ ≤ C * ‖A w‖

/-- A ray/WKB approximation is controlled by its residual in the exact Maxwell operator.
Unlike an output-discrepancy assumption, the right side is the equation residual. -/
theorem field_error_of_residual {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedSpace ℂ X] [NormedSpace ℂ Y]
    (A : X →L[ℂ] Y) (C ε : ℝ) (hC : 0 ≤ C)
    (hstable : ResidualStable A C) (u v : X) (source : Y)
    (hexact : A u = source) (hresidual : ‖A v - source‖ ≤ ε) :
    ‖u - v‖ ≤ C * ε := by
  have hr : ‖A (u - v)‖ = ‖A v - source‖ := by
    rw [map_sub, hexact, norm_sub_rev]
  exact (hstable (u - v)).trans (by rw [hr]; exact mul_le_mul_of_nonneg_left hresidual hC)

/-- Bounded linear observation transfers the field bound to a data/target bound. -/
theorem receiver_error_of_residual {X Y D : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup Y] [NormedAddCommGroup D]
    [NormedSpace ℂ X] [NormedSpace ℂ Y] [NormedSpace ℂ D]
    (A : X →L[ℂ] Y) (M : X →L[ℂ] D) (C ε : ℝ) (hC : 0 ≤ C)
    (hstable : ResidualStable A C) (u v : X) (source : Y)
    (hexact : A u = source) (hresidual : ‖A v - source‖ ≤ ε) :
    ‖M u - M v‖ ≤ ‖M‖ * (C * ε) := by
  calc
    ‖M u - M v‖ = ‖M (u - v)‖ := (map_sub M u v).symm ▸ rfl
    _ ≤ ‖M‖ * ‖u - v‖ := M.le_opNorm _
    _ ≤ ‖M‖ * (C * ε) := mul_le_mul_of_nonneg_left
      (field_error_of_residual A C ε hC hstable u v source hexact hresidual) (norm_nonneg _)

/-- High-frequency families need a uniform stable inverse and a residual rate.
The theorem proves their product rate without claiming the hypotheses for arbitrary media. -/
theorem geometric_optics_rate {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedSpace ℂ X] [NormedSpace ℂ Y]
    (A : ℝ → X →L[ℂ] Y) (u v : ℝ → X) (source : ℝ → Y)
    (C C₀ : ℝ) (hC : 0 ≤ C) (p : ℕ)
    (hstable : ∀ ε, 0 < ε → ResidualStable (A ε) C)
    (hexact : ∀ ε, 0 < ε → A ε (u ε) = source ε)
    (hresidual : ∀ ε, 0 < ε → ‖A ε (v ε) - source ε‖ ≤ C₀ * ε ^ p)
    {ε : ℝ} (hε : 0 < ε) :
    ‖u ε - v ε‖ ≤ C * C₀ * ε ^ p := by
  simpa only [mul_assoc] using
    field_error_of_residual (A ε) C (C₀ * ε ^ p) hC (hstable ε hε)
      (u ε) (v ε) (source ε) (hexact ε hε) (hresidual ε hε)
end GlobalLightfieldTheory
