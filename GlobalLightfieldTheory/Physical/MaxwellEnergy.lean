module
public import GlobalLightfieldTheory.Physical.Spaces
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
@[expose] public section
noncomputable section
open MeasureTheory
namespace GlobalLightfieldTheory

/-- Hilbert L² electric/magnetic fields, using the Euclidean component energy norm. -/
abbrev MaxwellEnergyField (Position : Type*) [MeasurableSpace Position] (ν : Measure Position) :=
  Lp (EuclideanSpace ℂ (Fin 3)) 2 ν

section Energy
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]

/-- Uniform dissipative constitutive form. The loss bound, not an inverse bound, is supplied. -/
def LossyConstitutive (material : X →L[ℂ] X) (α : ℝ) : Prop :=
  ∀ u, α * ‖u‖ ^ 2 ≤ (inner ℂ u (material u)).im

def scalarConstitutive (z : ℂ) : X →L[ℂ] X := z • ContinuousLinearMap.id ℂ X

theorem scalarConstitutive_loss (z : ℂ) (α : ℝ) (hα : α ≤ z.im) :
    LossyConstitutive (scalarConstitutive z : X →L[ℂ] X) α := by
  intro u
  have hu : inner ℂ u u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    convert! inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u using 1; simp [Complex.ofReal_pow]
  have him : (inner ℂ u (scalarConstitutive z u)).im = z.im * ‖u‖ ^ 2 := by
    simp only [scalarConstitutive, smul_apply, ContinuousLinearMap.id_apply,
      inner_smul_right, hu, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add]
  rw [him]
  exact mul_le_mul_of_nonneg_right hα (sq_nonneg _)

/-- The L² energy norm of the pair (E,H). -/
def maxwellPairNorm (E H : X) : ℝ := Real.sqrt (‖E‖ ^ 2 + ‖H‖ ^ 2)

omit [InnerProductSpace ℂ X] in
theorem maxwellPairNorm_nonneg (E H : X) : 0 ≤ maxwellPairNorm E H := Real.sqrt_nonneg _
omit [InnerProductSpace ℂ X] in
@[simp] theorem maxwellPairNorm_sq (E H : X) :
    maxwellPairNorm E H ^ 2 = ‖E‖ ^ 2 + ‖H‖ ^ 2 := Real.sq_sqrt (by positivity)

/-- The boundary Green defect; it is computed from fields/curl outputs and not silently set to zero. -/
def maxwellGreenDefect (E H curlE curlH : X) : ℝ :=
  (inner ℂ E curlH).re - (inner ℂ H curlE).re

/-- Negative of the standard electric Maxwell equation, with exp(-iωt) convention. -/
def maxwellEnergyResidualE (ω : ℝ) (ε : X →L[ℂ] X) (E curlH : X) : X :=
  -curlH - (Complex.I * (ω : ℂ)) • ε E

def maxwellEnergyResidualH (ω : ℝ) (μ : X →L[ℂ] X) (H curlE : X) : X :=
  curlE - (Complex.I * (ω : ℂ)) • μ H

/-- Exact Maxwell energy balance including the Green boundary term. -/
theorem maxwell_material_energy_identity (ω : ℝ) (ε μ : X →L[ℂ] X)
    (E H curlE curlH : X) :
    (inner ℂ E (maxwellEnergyResidualE ω ε E curlH)).re +
      (inner ℂ H (maxwellEnergyResidualH ω μ H curlE)).re +
      maxwellGreenDefect E H curlE curlH =
    ω * ((inner ℂ E (ε E)).im + (inner ℂ H (μ H)).im) := by
  simp [maxwellEnergyResidualE, maxwellEnergyResidualH, maxwellGreenDefect,
    inner_sub_right, inner_neg_right, inner_smul_right, Complex.mul_re, Complex.mul_im]
  ring

theorem maxwell_material_energy_lower (ω α : ℝ) (hω : 0 ≤ ω)
    (ε μ : X →L[ℂ] X) (hε : LossyConstitutive ε α) (hμ : LossyConstitutive μ α)
    (E H curlE curlH : X) :
    (ω * α) * maxwellPairNorm E H ^ 2 ≤
      (inner ℂ E (maxwellEnergyResidualE ω ε E curlH)).re +
      (inner ℂ H (maxwellEnergyResidualH ω μ H curlE)).re +
      maxwellGreenDefect E H curlE curlH := by
  rw [maxwell_material_energy_identity, maxwellPairNorm_sq]
  have he := hε E
  have hh := hμ H
  have hl := mul_le_mul_of_nonneg_left (add_le_add he hh) hω
  nlinarith

omit [InnerProductSpace ℂ X] in
/-- Pair Cauchy-Schwarz without introducing a different field norm. -/
theorem maxwell_pair_cauchy (E H R S : X) :
    ‖E‖ * ‖R‖ + ‖H‖ * ‖S‖ ≤ maxwellPairNorm E H * maxwellPairNorm R S := by
  have ha : 0 ≤ ‖E‖ * ‖R‖ + ‖H‖ * ‖S‖ := by positivity
  have hb : 0 ≤ maxwellPairNorm E H * maxwellPairNorm R S :=
    mul_nonneg (maxwellPairNorm_nonneg _ _) (maxwellPairNorm_nonneg _ _)
  apply (sq_le_sq₀ ha hb).mp
  rw [mul_pow, maxwellPairNorm_sq, maxwellPairNorm_sq]
  nlinarith [sq_nonneg (‖E‖ * ‖S‖ - ‖H‖ * ‖R‖)]

/-- The stable inverse constant 1/(ωα) is derived from material loss and Green cancellation.
The theorem applies to Hilbert L² fields and does not require boundedness of curl on all L². -/
theorem maxwell_loss_energy_bound (ω α : ℝ) (hω : 0 < ω) (hα : 0 < α)
    (ε μ : X →L[ℂ] X) (hε : LossyConstitutive ε α) (hμ : LossyConstitutive μ α)
    (E H curlE curlH : X) (hGreen : maxwellGreenDefect E H curlE curlH = 0) :
    maxwellPairNorm E H ≤
      maxwellPairNorm (maxwellEnergyResidualE ω ε E curlH)
        (maxwellEnergyResidualH ω μ H curlE) / (ω * α) := by
  let R := maxwellEnergyResidualE ω ε E curlH
  let S := maxwellEnergyResidualH ω μ H curlE
  have hl := maxwell_material_energy_lower ω α hω.le ε μ hε hμ E H curlE curlH
  rw [hGreen, add_zero] at hl
  change (ω * α) * maxwellPairNorm E H ^ 2 ≤ (inner ℂ E R).re + (inner ℂ H S).re at hl
  have hc := maxwell_pair_cauchy E H R S
  have he : (inner ℂ E R).re ≤ ‖E‖ * ‖R‖ := by
    convert! re_inner_le_norm (𝕜 := ℂ) E R using 1
  have hh : (inner ℂ H S).re ≤ ‖H‖ * ‖S‖ := by
    convert! re_inner_le_norm (𝕜 := ℂ) H S using 1
  have hwork : (ω * α) * maxwellPairNorm E H ^ 2 ≤
      maxwellPairNorm E H * maxwellPairNorm R S := by linarith
  by_cases hz : maxwellPairNorm E H = 0
  · rw [hz]
    exact div_nonneg (maxwellPairNorm_nonneg _ _) (mul_pos hω hα).le
  · have hn : 0 < maxwellPairNorm E H := lt_of_le_of_ne (maxwellPairNorm_nonneg _ _) (Ne.symm hz)
    have hb : (ω * α) * maxwellPairNorm E H ≤ maxwellPairNorm R S := by
      apply (mul_le_mul_iff_right₀ hn).mp
      calc
        maxwellPairNorm E H * ((ω * α) * maxwellPairNorm E H) =
            (ω * α) * maxwellPairNorm E H ^ 2 := by ring
        _ ≤ maxwellPairNorm E H * maxwellPairNorm R S := hwork
    apply (le_div_iff₀ (mul_pos hω hα)).mpr
    simpa only [mul_comm] using hb

/-- A nonzero boundary defect has an explicit energy budget rather than being discarded. -/
theorem maxwell_loss_boundary_budget (ω α β : ℝ) (hω : 0 < ω) (hα : 0 < α)
    (ε μ : X →L[ℂ] X) (hε : LossyConstitutive ε α) (hμ : LossyConstitutive μ α)
    (E H curlE curlH : X) (hGreen : maxwellGreenDefect E H curlE curlH ≤ β) :
    (ω * α) ^ 2 * maxwellPairNorm E H ^ 2 ≤
      maxwellPairNorm (maxwellEnergyResidualE ω ε E curlH)
        (maxwellEnergyResidualH ω μ H curlE) ^ 2 + 2 * (ω * α) * β := by
  let R := maxwellEnergyResidualE ω ε E curlH
  let S := maxwellEnergyResidualH ω μ H curlE
  have hl := maxwell_material_energy_lower ω α hω.le ε μ hε hμ E H curlE curlH
  change (ω * α) * maxwellPairNorm E H ^ 2 ≤ (inner ℂ E R).re + (inner ℂ H S).re +
    maxwellGreenDefect E H curlE curlH at hl
  have hc := maxwell_pair_cauchy E H R S
  have he : (inner ℂ E R).re ≤ ‖E‖ * ‖R‖ := by
    convert! re_inner_le_norm (𝕜 := ℂ) E R using 1
  have hh : (inner ℂ H S).re ≤ ‖H‖ * ‖S‖ := by
    convert! re_inner_le_norm (𝕜 := ℂ) H S using 1
  have hwork : (ω * α) * maxwellPairNorm E H ^ 2 ≤
      maxwellPairNorm E H * maxwellPairNorm R S + β := by linarith
  have hm := mul_le_mul_of_nonneg_left hwork (by positivity : 0 ≤ 2 * (ω * α))
  have hs := sq_nonneg ((ω * α) * maxwellPairNorm E H - maxwellPairNorm R S)
  nlinarith
end Energy
end GlobalLightfieldTheory
