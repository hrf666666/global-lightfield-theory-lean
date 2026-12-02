module
public import GlobalLightfieldTheory.Physical.MaxwellEnergy
public import Mathlib.Tactic.FieldSimp
@[expose] public section
noncomputable section
namespace GlobalLightfieldTheory
section Norms
variable {X : Type*} [NormedAddCommGroup X]

def maxwellWeightedNorm (a b : ℝ) (E H : X) : ℝ := Real.sqrt (a * ‖E‖ ^ 2 + b * ‖H‖ ^ 2)
def maxwellDualResidualNorm (a b : ℝ) (R S : X) : ℝ := Real.sqrt (‖R‖ ^ 2 / a + ‖S‖ ^ 2 / b)

theorem maxwellWeightedNorm_sq (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (E H : X) :
    maxwellWeightedNorm a b E H ^ 2 = a * ‖E‖ ^ 2 + b * ‖H‖ ^ 2 := Real.sq_sqrt (by positivity)

theorem maxwellDualResidualNorm_sq (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (R S : X) :
    maxwellDualResidualNorm a b R S ^ 2 = ‖R‖ ^ 2 / a + ‖S‖ ^ 2 / b := Real.sq_sqrt (by positivity)

/-- Weighted field/residual duality uses the two material loss constants separately. -/
theorem maxwell_weighted_cauchy (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (E H R S : X) :
    ‖E‖ * ‖R‖ + ‖H‖ * ‖S‖ ≤
      maxwellWeightedNorm a b E H * maxwellDualResidualNorm a b R S := by
  have hleft : 0 ≤ ‖E‖ * ‖R‖ + ‖H‖ * ‖S‖ := by positivity
  have hright : 0 ≤ maxwellWeightedNorm a b E H * maxwellDualResidualNorm a b R S := by
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  apply (sq_le_sq₀ hleft hright).mp
  rw [mul_pow, maxwellWeightedNorm_sq a b ha hb, maxwellDualResidualNorm_sq a b ha hb]
  have hcommon : ‖R‖ ^ 2 / a + ‖S‖ ^ 2 / b = (b * ‖R‖ ^ 2 + a * ‖S‖ ^ 2) / (a * b) := by
    field_simp
  rw [hcommon, ← mul_div_assoc]
  apply (le_div_iff₀ (mul_pos ha hb)).mpr
  nlinarith only [sq_nonneg (a * ‖E‖ * ‖S‖ - b * ‖H‖ * ‖R‖)]
end Norms

section Energy
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]

theorem maxwell_weighted_material_lower (ω a b : ℝ) (hω : 0 ≤ ω) (ha : 0 < a) (hb : 0 < b)
    (ε μ : X →L[ℂ] X) (hε : LossyConstitutive ε a) (hμ : LossyConstitutive μ b)
    (E H curlE curlH : X) :
    ω * maxwellWeightedNorm a b E H ^ 2 ≤
      (inner ℂ E (maxwellEnergyResidualE ω ε E curlH)).re +
      (inner ℂ H (maxwellEnergyResidualH ω μ H curlE)).re +
      maxwellGreenDefect E H curlE curlH := by
  rw [maxwell_material_energy_identity, maxwellWeightedNorm_sq a b ha hb]
  exact mul_le_mul_of_nonneg_left (add_le_add (hε E) (hμ H)) hω

/-- Coercivity in the constitutive-loss energy norm, with no common impedance normalization. -/
theorem maxwell_weighted_loss_bound (ω a b : ℝ) (hω : 0 < ω) (ha : 0 < a) (hb : 0 < b)
    (ε μ : X →L[ℂ] X) (hε : LossyConstitutive ε a) (hμ : LossyConstitutive μ b)
    (E H curlE curlH : X) (hGreen : maxwellGreenDefect E H curlE curlH = 0) :
    maxwellWeightedNorm a b E H ≤
      maxwellDualResidualNorm a b (maxwellEnergyResidualE ω ε E curlH)
        (maxwellEnergyResidualH ω μ H curlE) / ω := by
  let R := maxwellEnergyResidualE ω ε E curlH
  let S := maxwellEnergyResidualH ω μ H curlE
  have hl := maxwell_weighted_material_lower ω a b hω.le ha hb ε μ hε hμ E H curlE curlH
  rw [hGreen, add_zero] at hl
  change ω * maxwellWeightedNorm a b E H ^ 2 ≤ (inner ℂ E R).re + (inner ℂ H S).re at hl
  have hc := maxwell_weighted_cauchy a b ha hb E H R S
  have he : (inner ℂ E R).re ≤ ‖E‖ * ‖R‖ := by convert! re_inner_le_norm (𝕜 := ℂ) E R using 1
  have hh : (inner ℂ H S).re ≤ ‖H‖ * ‖S‖ := by convert! re_inner_le_norm (𝕜 := ℂ) H S using 1
  have hwork : ω * maxwellWeightedNorm a b E H ^ 2 ≤
      maxwellWeightedNorm a b E H * maxwellDualResidualNorm a b R S := by linarith
  by_cases hz : maxwellWeightedNorm a b E H = 0
  · rw [hz]
    exact div_nonneg (Real.sqrt_nonneg _) hω.le
  · have hn : 0 < maxwellWeightedNorm a b E H := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hz)
    have hbound : ω * maxwellWeightedNorm a b E H ≤ maxwellDualResidualNorm a b R S := by
      apply (mul_le_mul_iff_right₀ hn).mp
      calc
        maxwellWeightedNorm a b E H * (ω * maxwellWeightedNorm a b E H) =
            ω * maxwellWeightedNorm a b E H ^ 2 := by ring
        _ ≤ maxwellWeightedNorm a b E H * maxwellDualResidualNorm a b R S := hwork
    apply (le_div_iff₀ hω).mpr
    simpa only [mul_comm] using hbound

/-- Explicit boundary-defect contribution to the weighted Maxwell residual budget. -/
theorem maxwell_weighted_boundary_budget (ω a b β : ℝ) (hω : 0 < ω) (ha : 0 < a) (hb : 0 < b)
    (ε μ : X →L[ℂ] X) (hε : LossyConstitutive ε a) (hμ : LossyConstitutive μ b)
    (E H curlE curlH : X) (hGreen : maxwellGreenDefect E H curlE curlH ≤ β) :
    ω ^ 2 * maxwellWeightedNorm a b E H ^ 2 ≤
      maxwellDualResidualNorm a b (maxwellEnergyResidualE ω ε E curlH)
        (maxwellEnergyResidualH ω μ H curlE) ^ 2 + 2 * ω * β := by
  let R := maxwellEnergyResidualE ω ε E curlH
  let S := maxwellEnergyResidualH ω μ H curlE
  have hl := maxwell_weighted_material_lower ω a b hω.le ha hb ε μ hε hμ E H curlE curlH
  change ω * maxwellWeightedNorm a b E H ^ 2 ≤ (inner ℂ E R).re + (inner ℂ H S).re +
    maxwellGreenDefect E H curlE curlH at hl
  have hc := maxwell_weighted_cauchy a b ha hb E H R S
  have he : (inner ℂ E R).re ≤ ‖E‖ * ‖R‖ := by convert! re_inner_le_norm (𝕜 := ℂ) E R using 1
  have hh : (inner ℂ H S).re ≤ ‖H‖ * ‖S‖ := by convert! re_inner_le_norm (𝕜 := ℂ) H S using 1
  have hwork : ω * maxwellWeightedNorm a b E H ^ 2 ≤
      maxwellWeightedNorm a b E H * maxwellDualResidualNorm a b R S + β := by linarith
  have hm := mul_le_mul_of_nonneg_left hwork (by positivity : 0 ≤ 2 * ω)
  have hs := sq_nonneg (ω * maxwellWeightedNorm a b E H - maxwellDualResidualNorm a b R S)
  nlinarith
end Energy
end GlobalLightfieldTheory
