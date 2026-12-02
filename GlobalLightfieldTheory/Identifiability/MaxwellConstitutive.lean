module
public import GlobalLightfieldTheory.Physical.MaxwellEnergy
public import GlobalLightfieldTheory.Physical.MaxwellFourier
public import GlobalLightfieldTheory.Identifiability.Nonlinear
public import Mathlib.Tactic.Abel
@[expose] public section

namespace GlobalLightfieldTheory

section ScalarMaxwell
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]

private theorem scalar_smul_injective_of_ne_zero (x : X) (hx : x ≠ 0)
    {a b : ℂ} (hab : a • x = b • x) : a = b := by
  have hz : (a - b) • x = 0 := by
    rw [sub_smul]
    exact sub_eq_zero.mpr hab
  rcases smul_eq_zero.mp hz with hab0 | hx0
  · exact sub_eq_zero.mp hab0
  · exact False.elim (hx hx0)

private theorem maxwellEnergyResidualE_scalar (ω : ℝ) (ε : ℂ) (E curlH : X) :
    maxwellEnergyResidualE ω (scalarConstitutive ε) E curlH =
      -curlH - ((Complex.I * (ω : ℂ)) * ε) • E := by
  simp [maxwellEnergyResidualE, scalarConstitutive, smul_smul, mul_assoc]

private theorem maxwellEnergyResidualH_scalar (ω : ℝ) (μ : ℂ) (H curlE : X) :
    maxwellEnergyResidualH ω (scalarConstitutive μ) H curlE =
      curlE - ((Complex.I * (ω : ℂ)) * μ) • H := by
  simp [maxwellEnergyResidualH, scalarConstitutive, smul_smul, mul_assoc]

/-- For a common curl operator and source, equal nonzero full fields identify scalar
permittivity and permeability by cancelling their actual Maxwell residual equations. -/
theorem maxwell_scalar_source_identifiability
    (ω : ℝ) (hω : 0 < ω) (curl : X → X) (sourceE sourceH E H : X)
    (ε₀ ε₁ μ₀ μ₁ : ℂ) (hE : E ≠ 0) (hH : H ≠ 0)
    (hE₀ : maxwellEnergyResidualE ω (scalarConstitutive ε₀) E (curl H) = sourceE)
    (hE₁ : maxwellEnergyResidualE ω (scalarConstitutive ε₁) E (curl H) = sourceE)
    (hH₀ : maxwellEnergyResidualH ω (scalarConstitutive μ₀) H (curl E) = sourceH)
    (hH₁ : maxwellEnergyResidualH ω (scalarConstitutive μ₁) H (curl E) = sourceH) :
    ε₀ = ε₁ ∧ μ₀ = μ₁ := by
  have hcω : Complex.I * (ω : ℂ) ≠ 0 := by
    apply mul_ne_zero Complex.I_ne_zero
    exact_mod_cast (ne_of_gt hω)
  have hresE := hE₀.trans hE₁.symm
  simp only [maxwellEnergyResidualE_scalar] at hresE
  have htermsE : ((Complex.I * (ω : ℂ)) * ε₀) • E =
      ((Complex.I * (ω : ℂ)) * ε₁) • E := (sub_right_inj.mp hresE)
  have hcoeffE := scalar_smul_injective_of_ne_zero E hE htermsE
  have hε : ε₀ = ε₁ := mul_left_cancel₀ hcω hcoeffE
  have hresH := hH₀.trans hH₁.symm
  simp only [maxwellEnergyResidualH_scalar] at hresH
  have htermsH : ((Complex.I * (ω : ℂ)) * μ₀) • H =
      ((Complex.I * (ω : ℂ)) * μ₁) • H := (sub_right_inj.mp hresH)
  have hcoeffH := scalar_smul_injective_of_ne_zero H hH htermsH
  have hμ : μ₀ = μ₁ := mul_left_cancel₀ hcω hcoeffH
  exact ⟨hε, hμ⟩

/-- Fourier-mode specialization of exact scalar identifiability. The observed data are
the full complex mode vectors E and H, not intensities, RGB values, or a finite-aperture claim. -/
theorem fourier_maxwell_scalar_source_identifiability
    (ω : ℝ) (hω : 0 < ω) (k : Fin 3 → ℝ) (sourceE sourceH E H : EnergyVector3)
    (ε₀ ε₁ μ₀ μ₁ : ℂ) (hE : E ≠ 0) (hH : H ≠ 0)
    (hE₀ : maxwellEnergyResidualE ω (scalarConstitutive ε₀) E (fourierCurl k H) = sourceE)
    (hE₁ : maxwellEnergyResidualE ω (scalarConstitutive ε₁) E (fourierCurl k H) = sourceE)
    (hH₀ : maxwellEnergyResidualH ω (scalarConstitutive μ₀) H (fourierCurl k E) = sourceH)
    (hH₁ : maxwellEnergyResidualH ω (scalarConstitutive μ₁) H (fourierCurl k E) = sourceH) :
    ε₀ = ε₁ ∧ μ₀ = μ₁ :=
  maxwell_scalar_source_identifiability ω hω (fourierCurl k) sourceE sourceH E H
    ε₀ ε₁ μ₀ μ₁ hE hH hE₀ hE₁ hH₀ hH₁

private theorem scalar_source_coefficient_bound
    (ω : ℝ) (c α : ℂ) (hc : ‖c‖ = ω) (hα : ‖α‖ = 1)
    (z₀ z₁ : ℂ) (u₀ u₁ d₀ d₁ source : X)
    (h₀ : α • d₀ - (c * z₀) • u₀ = source)
    (h₁ : α • d₁ - (c * z₁) • u₁ = source) :
    ω * ‖u₀‖ * ‖z₁ - z₀‖ ≤
      ‖d₁ - d₀‖ + ω * ‖z₁‖ * ‖u₁ - u₀‖ := by
  let a₀ : X := (c * z₀) • u₀
  let a₁ : X := (c * z₁) • u₁
  have hres : α • d₀ - a₀ = α • d₁ - a₁ := h₀.trans h₁.symm
  have hpositive : α • d₀ + a₁ = α • d₁ + a₀ := by
    have ht := congrArg (fun x : X => x + (a₀ + a₁)) hres
    simpa [a₀, a₁, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using ht
  have hscaledDiff : α • (d₁ - d₀) = a₁ - a₀ := by
    have ht := congrArg (fun x : X => x - (α • d₀ + a₀)) hpositive.symm
    have hdiff : α • d₁ - α • d₀ = a₁ - a₀ := by
      abel_nf at ht ⊢
      exact ht
    simpa only [smul_sub] using hdiff
  have hfieldSplit : u₁ = u₀ + (u₁ - u₀) := by
    calc
      u₁ = (u₁ - u₀) + u₀ := (sub_add_cancel u₁ u₀).symm
      _ = u₀ + (u₁ - u₀) := add_comm _ _
  have hsplit : (c * z₁) • u₁ =
      (c * z₁) • u₀ + (c * z₁) • (u₁ - u₀) := by
    calc
      (c * z₁) • u₁ = (c * z₁) • (u₀ + (u₁ - u₀)) :=
        congrArg (fun u : X => (c * z₁) • u) hfieldSplit
      _ = (c * z₁) • u₀ + (c * z₁) • (u₁ - u₀) := by rw [smul_add]
  have hdecomp : a₁ - a₀ =
      (c * (z₁ - z₀)) • u₀ + (c * z₁) • (u₁ - u₀) := by
    change ((c * z₁) • u₁) - ((c * z₀) • u₀) = _
    calc
      ((c * z₁) • u₁) - ((c * z₀) • u₀) =
          ((c * z₁) • u₀ + (c * z₁) • (u₁ - u₀)) - ((c * z₀) • u₀) := by
        rw [hsplit]
      _ = ((c * z₁) • u₀ - (c * z₀) • u₀) + (c * z₁) • (u₁ - u₀) := by
        simp [sub_eq_add_neg, add_assoc, add_left_comm]
      _ = ((c * z₁ - c * z₀) • u₀) + (c * z₁) • (u₁ - u₀) := by
        rw [← sub_smul]
      _ = (c * (z₁ - z₀)) • u₀ + (c * z₁) • (u₁ - u₀) := by
        have hscalar : c * z₁ - c * z₀ = c * (z₁ - z₀) := by ring
        rw [hscalar]
  have hvec : (c * (z₁ - z₀)) • u₀ =
      α • (d₁ - d₀) - (c * z₁) • (u₁ - u₀) := by
    calc
      (c * (z₁ - z₀)) • u₀ = (a₁ - a₀) - (c * z₁) • (u₁ - u₀) := by
        rw [hdecomp]
        simp [sub_eq_add_neg, add_assoc]
      _ = α • (d₁ - d₀) - (c * z₁) • (u₁ - u₀) := by rw [hscaledDiff]
  have htriangle : ‖(c * (z₁ - z₀)) • u₀‖ ≤
      ‖α • (d₁ - d₀)‖ + ‖(c * z₁) • (u₁ - u₀)‖ := by
    rw [hvec]
    exact norm_sub_le _ _
  have htargetNorm : ‖(c * (z₁ - z₀)) • u₀‖ =
      ω * ‖z₁ - z₀‖ * ‖u₀‖ := by
    rw [← smul_smul, norm_smul, norm_smul, hc]
    ring
  have hcurlNorm : ‖α • (d₁ - d₀)‖ = ‖d₁ - d₀‖ := by
    rw [norm_smul, hα]
    simp
  have herrNorm : ‖(c * z₁) • (u₁ - u₀)‖ =
      ω * ‖z₁‖ * ‖u₁ - u₀‖ := by
    rw [← smul_smul, norm_smul, norm_smul, hc]
    ring
  rw [htargetNorm, hcurlNorm, herrNorm] at htriangle
  calc
    ω * ‖u₀‖ * ‖z₁ - z₀‖ = ω * ‖z₁ - z₀‖ * ‖u₀‖ := by ring
    _ ≤ ‖d₁ - d₀‖ + ω * ‖z₁‖ * ‖u₁ - u₀‖ := htriangle

/-- Electric constitutive coefficient error bound from two actual Maxwell residuals
with the same source. The curl difference is kept explicit, so no global curl norm bound
is assumed. -/
theorem maxwell_scalar_e_coefficient_bound
    (ω : ℝ) (hω : 0 < ω) (ε₀ ε₁ : ℂ) (E₀ E₁ curlH₀ curlH₁ sourceE : X)
    (h₀ : maxwellEnergyResidualE ω (scalarConstitutive ε₀) E₀ curlH₀ = sourceE)
    (h₁ : maxwellEnergyResidualE ω (scalarConstitutive ε₁) E₁ curlH₁ = sourceE) :
    ω * ‖E₀‖ * ‖ε₁ - ε₀‖ ≤
      ‖curlH₁ - curlH₀‖ + ω * ‖ε₁‖ * ‖E₁ - E₀‖ := by
  let c : ℂ := Complex.I * (ω : ℂ)
  have hc : ‖c‖ = ω := by
    dsimp [c]
    rw [norm_mul]
    simp [abs_of_pos hω]
  have hα : ‖(-1 : ℂ)‖ = 1 := by norm_num
  have h₀' : (-1 : ℂ) • curlH₀ - (c * ε₀) • E₀ = sourceE := by
    simpa [maxwellEnergyResidualE, scalarConstitutive, c, smul_smul, mul_assoc] using h₀
  have h₁' : (-1 : ℂ) • curlH₁ - (c * ε₁) • E₁ = sourceE := by
    simpa [maxwellEnergyResidualE, scalarConstitutive, c, smul_smul, mul_assoc] using h₁
  have hb := scalar_source_coefficient_bound ω c (-1) hc hα ε₀ ε₁ E₀ E₁
    curlH₀ curlH₁ sourceE h₀' h₁'
  simpa [mul_comm, mul_left_comm, mul_assoc] using hb

/-- Magnetic constitutive coefficient error bound from two actual Maxwell residuals
with the same source. -/
theorem maxwell_scalar_h_coefficient_bound
    (ω : ℝ) (hω : 0 < ω) (μ₀ μ₁ : ℂ) (H₀ H₁ curlE₀ curlE₁ sourceH : X)
    (h₀ : maxwellEnergyResidualH ω (scalarConstitutive μ₀) H₀ curlE₀ = sourceH)
    (h₁ : maxwellEnergyResidualH ω (scalarConstitutive μ₁) H₁ curlE₁ = sourceH) :
    ω * ‖H₀‖ * ‖μ₁ - μ₀‖ ≤
      ‖curlE₁ - curlE₀‖ + ω * ‖μ₁‖ * ‖H₁ - H₀‖ := by
  let c : ℂ := Complex.I * (ω : ℂ)
  have hc : ‖c‖ = ω := by
    dsimp [c]
    rw [norm_mul]
    simp [abs_of_pos hω]
  have hα : ‖(1 : ℂ)‖ = 1 := by norm_num
  have h₀' : (1 : ℂ) • curlE₀ - (c * μ₀) • H₀ = sourceH := by
    simpa [maxwellEnergyResidualH, scalarConstitutive, c, smul_smul, mul_assoc] using h₀
  have h₁' : (1 : ℂ) • curlE₁ - (c * μ₁) • H₁ = sourceH := by
    simpa [maxwellEnergyResidualH, scalarConstitutive, c, smul_smul, mul_assoc] using h₁
  have hb := scalar_source_coefficient_bound ω c 1 hc hα μ₀ μ₁ H₀ H₁
    curlE₀ curlE₁ sourceH h₀' h₁'
  simpa [mul_comm, mul_left_comm, mul_assoc] using hb

end ScalarMaxwell

/-- Per-mode electric stability bound using the actual difference of Fourier curl values. -/
theorem fourier_maxwell_scalar_e_coefficient_bound
    (ω : ℝ) (hω : 0 < ω) (k : Fin 3 → ℝ) (ε₀ ε₁ : ℂ)
    (E₀ E₁ H₀ H₁ sourceE : EnergyVector3)
    (h₀ : maxwellEnergyResidualE ω (scalarConstitutive ε₀) E₀ (fourierCurl k H₀) = sourceE)
    (h₁ : maxwellEnergyResidualE ω (scalarConstitutive ε₁) E₁ (fourierCurl k H₁) = sourceE) :
    ω * ‖E₀‖ * ‖ε₁ - ε₀‖ ≤
      ‖fourierCurl k H₁ - fourierCurl k H₀‖ + ω * ‖ε₁‖ * ‖E₁ - E₀‖ :=
  maxwell_scalar_e_coefficient_bound ω hω ε₀ ε₁ E₀ E₁
    (fourierCurl k H₀) (fourierCurl k H₁) sourceE h₀ h₁

/-- Per-mode magnetic stability bound using the actual difference of Fourier curl values. -/
theorem fourier_maxwell_scalar_h_coefficient_bound
    (ω : ℝ) (hω : 0 < ω) (k : Fin 3 → ℝ) (μ₀ μ₁ : ℂ)
    (H₀ H₁ E₀ E₁ sourceH : EnergyVector3)
    (h₀ : maxwellEnergyResidualH ω (scalarConstitutive μ₀) H₀ (fourierCurl k E₀) = sourceH)
    (h₁ : maxwellEnergyResidualH ω (scalarConstitutive μ₁) H₁ (fourierCurl k E₁) = sourceH) :
    ω * ‖H₀‖ * ‖μ₁ - μ₀‖ ≤
      ‖fourierCurl k E₁ - fourierCurl k E₀‖ + ω * ‖μ₁‖ * ‖H₁ - H₀‖ :=
  maxwell_scalar_h_coefficient_bound ω hω μ₀ μ₁ H₀ H₁
    (fourierCurl k E₀) (fourierCurl k E₁) sourceH h₀ h₁

/-- Admissibility for a homogeneous scalar Maxwell coefficient pair and one full complex
Fourier-mode field observation under a fixed curl operator and source pair. -/
def ScalarMaxwellAdmissible (ω : ℝ) (curl : EnergyVector3 → EnergyVector3)
    (sourceE sourceH : EnergyVector3) (material : ℂ × ℂ)
    (field : EnergyVector3 × EnergyVector3) : Prop :=
  field.1 ≠ 0 ∧ field.2 ≠ 0 ∧
    maxwellEnergyResidualE ω (scalarConstitutive material.1) field.1 (curl field.2) = sourceE ∧
    maxwellEnergyResidualH ω (scalarConstitutive material.2) field.2 (curl field.1) = sourceH

/-- The nonlinear coefficient-to-full-field map is fiber-constant on any admissible
parameter set. Its observation is the full complex pair (E,H) for one mode. -/
theorem scalarMaxwell_fullField_fiberConstant
    (ω : ℝ) (hω : 0 < ω) (curl : EnergyVector3 → EnergyVector3)
    (sourceE sourceH : EnergyVector3) (A : Set (ℂ × ℂ))
    (fieldMap : {p : ℂ × ℂ // p ∈ A} → EnergyVector3 × EnergyVector3)
    (hadmissible : ∀ p, ScalarMaxwellAdmissible ω curl sourceE sourceH p.val (fieldMap p)) :
    FiberConstant fieldMap (fun p => p.val) := by
  intro p q hpq
  have hEobs := congrArg Prod.fst hpq
  have hHobs := congrArg Prod.snd hpq
  rcases hadmissible p with ⟨hpE, hpH, hpEqE, hpEqH⟩
  rcases hadmissible q with ⟨_, _, hqEqE, hqEqH⟩
  rw [← hEobs, ← hHobs] at hqEqE hqEqH
  have hmaterial := maxwell_scalar_source_identifiability ω hω curl sourceE sourceH
    (fieldMap p).1 (fieldMap p).2 p.val.1 q.val.1 p.val.2 q.val.2
    hpE hpH hpEqE hqEqE hpEqH hqEqH
  rcases hmaterial with ⟨hε, hμ⟩
  exact Prod.ext hε hμ

end GlobalLightfieldTheory
