module
public import GlobalLightfieldTheory.Physical.FourierLpLift
public import GlobalLightfieldTheory.Physical.MaxwellModeSolver
public import GlobalLightfieldTheory.Analysis.MaxwellEnergyBridge
@[expose] public section
noncomputable section
open MeasureTheory
namespace GlobalLightfieldTheory

/-- Uniformly lossy homogeneous Maxwell equations have an L² solution on the full
countable Fourier graph. Existence is constructed from the finite-mode inverse and
L² domination; an inverse or an existing solution is not a hypothesis. -/
theorem countable_maxwell_exists {I : Type*} [MeasurableSpace I] [Countable I]
    [MeasurableSingletonClass I] (ν : Measure I) (k : I → Fin 3 → ℝ)
    (ω α : ℝ) (hω : 0 < ω) (hα : 0 < α) (ε μ : ℂ)
    (hε : α ≤ ε.im) (hμ : α ≤ μ.im) (R S : MaxwellEnergyField I ν) :
    ∃ E H curlE curlH : MaxwellEnergyField I ν,
      FourierCurlGraph ν k E curlE ∧ FourierCurlGraph ν k H curlH ∧
      maxwellEnergyResidualE ω (scalarConstitutive ε) E curlH = R ∧
      maxwellEnergyResidualH ω (scalarConstitutive μ) H curlE = S := by
  let e : I → EnergyVector3 := fun n =>
    (fourierModeSolver ω α hω hα ε μ hε hμ (k n) (R n, S n)).1
  let h : I → EnergyVector3 := fun n =>
    (fourierModeSolver ω α hω hα ε μ hε hμ (k n) (R n, S n)).2
  have he : MemLp e 2 ν := by
    apply countable_maxwell_memLp_of_bound ν R S (ω * α)⁻¹ e
    intro n
    simpa only [e, div_eq_mul_inv, mul_comm] using
      fourierModeSolver_fst_bound ω α hω hα ε μ hε hμ (k n) (R n, S n)
  have hh : MemLp h 2 ν := by
    apply countable_maxwell_memLp_of_bound ν R S (ω * α)⁻¹ h
    intro n
    simpa only [h, div_eq_mul_inv, mul_comm] using
      fourierModeSolver_snd_bound ω α hω hα ε μ hε hμ (k n) (R n, S n)
  let E := he.toLp e
  let H := hh.toLp h
  let ce := Complex.I * (ω : ℂ) * ε
  let ch := Complex.I * (ω : ℂ) * μ
  let curlE := S + ch • H
  let curlH := -R - ce • E
  have hemode (n : I) : -fourierCurl (k n) (h n) - ce • e n = R n := by
    have hs := congrArg Prod.fst
      (fourierModeSolver_solves ω α hω hα ε μ hε hμ (k n) (R n, S n))
    change maxwellEnergyResidualE ω (scalarConstitutive ε) (e n) (fourierCurl (k n) (h n)) = R n at hs
    simpa only [maxwellEnergyResidualE, scalarConstitutive, smul_apply,
      ContinuousLinearMap.id_apply, smul_smul, ce] using hs
  have hhmode (n : I) : fourierCurl (k n) (e n) - ch • h n = S n := by
    have hs := congrArg Prod.snd
      (fourierModeSolver_solves ω α hω hα ε μ hε hμ (k n) (R n, S n))
    change maxwellEnergyResidualH ω (scalarConstitutive μ) (h n) (fourierCurl (k n) (e n)) = S n at hs
    simpa only [maxwellEnergyResidualH, scalarConstitutive, smul_apply,
      ContinuousLinearMap.id_apply, smul_smul, ch] using hs
  have hgE : FourierCurlGraph ν k E curlE := by
    filter_upwards [he.coeFn_toLp, hh.coeFn_toLp, Lp.coeFn_add S (ch • H),
      Lp.coeFn_smul ch H] with n hen hhn hcn hsn
    change E n = e n at hen
    change H n = h n at hhn
    change (S + ch • H) n = fourierCurl (k n) (E n)
    rw [hcn]
    change S n + (ch • H) n = fourierCurl (k n) (E n)
    rw [hsn]
    change S n + ch • H n = fourierCurl (k n) (E n)
    rw [hen, hhn]
    exact (sub_eq_iff_eq_add.mp (hhmode n)).symm
  have hgH : FourierCurlGraph ν k H curlH := by
    filter_upwards [he.coeFn_toLp, hh.coeFn_toLp, Lp.coeFn_sub (-R) (ce • E),
      Lp.coeFn_neg R, Lp.coeFn_smul ce E] with n hen hhn hcn hrn hsn
    change E n = e n at hen
    change H n = h n at hhn
    change (-R - ce • E) n = fourierCurl (k n) (H n)
    rw [hcn]
    change (-R) n - (ce • E) n = fourierCurl (k n) (H n)
    rw [hrn, hsn]
    change -R n - ce • E n = fourierCurl (k n) (H n)
    rw [hen, hhn, ← hemode n]
    abel
  refine ⟨E, H, curlE, curlH, hgE, hgH, ?_, ?_⟩
  · simp only [maxwellEnergyResidualE, scalarConstitutive, smul_apply,
      ContinuousLinearMap.id_apply, smul_smul]
    change -(-R - ce • E) - ce • E = R
    abel
  · simp only [maxwellEnergyResidualH, scalarConstitutive, smul_apply,
      ContinuousLinearMap.id_apply, smul_smul]
    change S + ch • H - ch • H = S
    abel

/-- Homogeneous positive-loss Maxwell solutions are unique on the full L² curl graph. -/
theorem maxwell_fourier_unique {I : Type*} [MeasurableSpace I] {ν : Measure I}
    (k : I → Fin 3 → ℝ) (ω α : ℝ) (hω : 0 < ω) (hα : 0 < α)
    (ε μ : ℂ) (hε : α ≤ ε.im) (hμ : α ≤ μ.im)
    (E₁ H₁ cE₁ cH₁ E₀ H₀ cE₀ cH₀ : MaxwellEnergyField I ν)
    (hgE₁ : FourierCurlGraph ν k E₁ cE₁) (hgH₁ : FourierCurlGraph ν k H₁ cH₁)
    (hgE₀ : FourierCurlGraph ν k E₀ cE₀) (hgH₀ : FourierCurlGraph ν k H₀ cH₀)
    (hrE : maxwellEnergyResidualE ω (scalarConstitutive ε) E₁ cH₁ =
      maxwellEnergyResidualE ω (scalarConstitutive ε) E₀ cH₀)
    (hrH : maxwellEnergyResidualH ω (scalarConstitutive μ) H₁ cE₁ =
      maxwellEnergyResidualH ω (scalarConstitutive μ) H₀ cE₀) : E₁ = E₀ ∧ H₁ = H₀ := by
  have hgE := fourier_graph_sub k E₁ cE₁ E₀ cE₀ hgE₁ hgE₀
  have hgH := fourier_graph_sub k H₁ cH₁ H₀ cH₀ hgH₁ hgH₀
  have hb := maxwell_loss_energy_bound ω α hω hα
    (scalarConstitutive ε) (scalarConstitutive μ)
    (scalarConstitutive_loss ε α hε) (scalarConstitutive_loss μ α hμ)
    (E₁ - E₀) (H₁ - H₀) (cE₁ - cE₀) (cH₁ - cH₀)
    (fourier_graph_green_defect k _ _ _ _ hgE hgH)
  rw [maxwellEnergyResidualE_sub, maxwellEnergyResidualH_sub, hrE, hrH,
    sub_self, sub_self] at hb
  have hz : maxwellPairNorm (E₁ - E₀) (H₁ - H₀) = 0 := by
    apply le_antisymm
    · simpa [maxwellPairNorm] using hb
    · exact maxwellPairNorm_nonneg _ _
  have hs := maxwellPairNorm_sq (E₁ - E₀) (H₁ - H₀)
  rw [hz] at hs
  have he : ‖E₁ - E₀‖ = 0 := by nlinarith [sq_nonneg ‖H₁ - H₀‖, norm_nonneg (E₁ - E₀)]
  have hh : ‖H₁ - H₀‖ = 0 := by nlinarith [sq_nonneg ‖E₁ - E₀‖, norm_nonneg (H₁ - H₀)]
  exact ⟨sub_eq_zero.mp (norm_eq_zero.mp he), sub_eq_zero.mp (norm_eq_zero.mp hh)⟩

/-- Specialization to the physical reciprocal lattice Z³, with no truncation. -/
theorem maxwell_lattice_exists (ω α : ℝ) (hω : 0 < ω) (hα : 0 < α)
    (ε μ : ℂ) (hε : α ≤ ε.im) (hμ : α ≤ μ.im) (R S : MaxwellLatticeField) :
    ∃ E H curlE curlH : MaxwellLatticeField,
      FourierCurlGraph Measure.count maxwellLatticeWaveVector E curlE ∧
      FourierCurlGraph Measure.count maxwellLatticeWaveVector H curlH ∧
      maxwellEnergyResidualE ω (scalarConstitutive ε) E curlH = R ∧
      maxwellEnergyResidualH ω (scalarConstitutive μ) H curlE = S :=
  countable_maxwell_exists Measure.count maxwellLatticeWaveVector ω α hω hα ε μ hε hμ R S

end GlobalLightfieldTheory
