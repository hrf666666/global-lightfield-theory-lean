module
public import GlobalLightfieldTheory.Physical.MaxwellWeightedEnergy
public import Mathlib.Tactic.Abel
@[expose] public section
noncomputable section
namespace GlobalLightfieldTheory
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]

theorem maxwellEnergyResidualE_sub (ω : ℝ) (ε : X →L[ℂ] X) (E₁ E₀ curlH₁ curlH₀ : X) :
    maxwellEnergyResidualE ω ε (E₁ - E₀) (curlH₁ - curlH₀) =
      maxwellEnergyResidualE ω ε E₁ curlH₁ - maxwellEnergyResidualE ω ε E₀ curlH₀ := by
  simp only [maxwellEnergyResidualE, map_sub, smul_sub]
  abel

theorem maxwellEnergyResidualH_sub (ω : ℝ) (μ : X →L[ℂ] X) (H₁ H₀ curlE₁ curlE₀ : X) :
    maxwellEnergyResidualH ω μ (H₁ - H₀) (curlE₁ - curlE₀) =
      maxwellEnergyResidualH ω μ H₁ curlE₁ - maxwellEnergyResidualH ω μ H₀ curlE₀ := by
  simp only [maxwellEnergyResidualH, map_sub, smul_sub]
  abel

/-- Exact/approximate fields in a common Green domain have a residual error bound
whose stability factor is derived from material loss and frequency. -/
theorem maxwell_weighted_approximation_error (ω a b η : ℝ)
    (hω : 0 < ω) (ha : 0 < a) (hb : 0 < b)
    (ε μ : X →L[ℂ] X) (hε : LossyConstitutive ε a) (hμ : LossyConstitutive μ b)
    (E₀ H₀ curlE₀ curlH₀ E₁ H₁ curlE₁ curlH₁ sourceE sourceH : X)
    (hexactE : maxwellEnergyResidualE ω ε E₀ curlH₀ = sourceE)
    (hexactH : maxwellEnergyResidualH ω μ H₀ curlE₀ = sourceH)
    (hGreen : maxwellGreenDefect (E₁ - E₀) (H₁ - H₀) (curlE₁ - curlE₀) (curlH₁ - curlH₀) = 0)
    (hresidual : maxwellDualResidualNorm a b
      (maxwellEnergyResidualE ω ε E₁ curlH₁ - sourceE)
      (maxwellEnergyResidualH ω μ H₁ curlE₁ - sourceH) ≤ η) :
    maxwellWeightedNorm a b (E₁ - E₀) (H₁ - H₀) ≤ η / ω := by
  have h := maxwell_weighted_loss_bound ω a b hω ha hb ε μ hε hμ
    (E₁ - E₀) (H₁ - H₀) (curlE₁ - curlE₀) (curlH₁ - curlH₀) hGreen
  rw [maxwellEnergyResidualE_sub, maxwellEnergyResidualH_sub, hexactE, hexactH] at h
  exact h.trans ((div_le_div_iff_of_pos_right hω).mpr hresidual)

/-- For ω=1/h, a C₀ h^p equation-residual bound yields a C₀ h^(p+1)
constitutive-energy bound. Constructing that residual for a physical WKB ansatz
remains a separate required theorem, not an assumption about the final field error. -/
theorem lossy_maxwell_residual_rate (h C₀ a b : ℝ) (p : ℕ)
    (hh : 0 < h) (ha : 0 < a) (hb : 0 < b)
    (ε μ : X →L[ℂ] X) (hε : LossyConstitutive ε a) (hμ : LossyConstitutive μ b)
    (E₀ H₀ curlE₀ curlH₀ E₁ H₁ curlE₁ curlH₁ sourceE sourceH : X)
    (hexactE : maxwellEnergyResidualE (1 / h) ε E₀ curlH₀ = sourceE)
    (hexactH : maxwellEnergyResidualH (1 / h) μ H₀ curlE₀ = sourceH)
    (hGreen : maxwellGreenDefect (E₁ - E₀) (H₁ - H₀) (curlE₁ - curlE₀) (curlH₁ - curlH₀) = 0)
    (hresidual : maxwellDualResidualNorm a b
      (maxwellEnergyResidualE (1 / h) ε E₁ curlH₁ - sourceE)
      (maxwellEnergyResidualH (1 / h) μ H₁ curlE₁ - sourceH) ≤ C₀ * h ^ p) :
    maxwellWeightedNorm a b (E₁ - E₀) (H₁ - H₀) ≤ C₀ * h ^ (p + 1) := by
  have hbound := maxwell_weighted_approximation_error (1 / h) a b (C₀ * h ^ p)
    (by positivity) ha hb ε μ hε hμ E₀ H₀ curlE₀ curlH₀ E₁ H₁ curlE₁ curlH₁
    sourceE sourceH hexactE hexactH hGreen hresidual
  simpa only [div_div, div_one, mul_one, one_mul, pow_succ, div_eq_mul_inv, inv_inv, mul_assoc] using hbound
end GlobalLightfieldTheory
