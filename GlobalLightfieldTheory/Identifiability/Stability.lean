module
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Tactic.Linarith
@[expose] public section
namespace GlobalLightfieldTheory

/-- Global target modulus measured in data distance. -/
def TargetModulus {Θ Y Z : Type*} [PseudoMetricSpace Y] [PseudoMetricSpace Z]
    (F : Θ → Y) (P : Θ → Z) (ω : ℝ → ℝ) : Prop :=
  ∀ x y ε, dist (F x) (F y) ≤ ε → dist (P x) (P y) ≤ ω ε

/-- UT12: bridge errors are explicit inputs, not physical conclusions. -/
theorem bridge_reconstruction_bound {Θ Y Z : Type*}
    [PseudoMetricSpace Y] [PseudoMetricSpace Z]
    (F Fapprox : Θ → Y) (P Papprox : Θ → Z) (ω : ℝ → ℝ)
    (xhat truth : Θ) (data : Y) (ηF ηP ρ δ : ℝ)
    (hmod : TargetModulus F P ω)
    (hforward : dist (F xhat) (Fapprox xhat) ≤ ηF)
    (htarget : dist (Papprox xhat) (P xhat) ≤ ηP)
    (hresidual : dist (Fapprox xhat) data ≤ ρ)
    (hnoise : dist data (F truth) ≤ δ) :
    dist (Papprox xhat) (P truth) ≤ ηP + ω (ηF + ρ + δ) := by
  have hdata : dist (F xhat) (F truth) ≤ ηF + ρ + δ := by
    have ht1 := dist_triangle (F xhat) (Fapprox xhat) data
    have ht2 := dist_triangle (F xhat) data (F truth)
    linarith
  exact (dist_triangle (Papprox xhat) (P xhat) (P truth)).trans
    (add_le_add htarget (hmod xhat truth _ hdata))

/-- UT13 with a positive global inverse-stability constant γ. -/
theorem bridge_reconstruction_lipschitz {Θ Y Z : Type*}
    [PseudoMetricSpace Y] [PseudoMetricSpace Z]
    (F Fapprox : Θ → Y) (P Papprox : Θ → Z)
    (xhat truth : Θ) (data : Y) (ηF ηP ρ δ γ : ℝ)
    (hγ : 0 < γ)
    (hinverse : ∀ x y, dist (P x) (P y) ≤ dist (F x) (F y) / γ)
    (hforward : dist (F xhat) (Fapprox xhat) ≤ ηF)
    (htarget : dist (Papprox xhat) (P xhat) ≤ ηP)
    (hresidual : dist (Fapprox xhat) data ≤ ρ)
    (hnoise : dist data (F truth) ≤ δ) :
    dist (Papprox xhat) (P truth) ≤ ηP + (ηF + ρ + δ) / γ := by
  apply bridge_reconstruction_bound F Fapprox P Papprox (fun t => t / γ)
    xhat truth data ηF ηP ρ δ
  · intro x y ε hε
    exact (hinverse x y).trans ((div_le_div_iff_of_pos_right hγ).mpr hε)
  · exact hforward
  · exact htarget
  · exact hresidual
  · exact hnoise
end GlobalLightfieldTheory
