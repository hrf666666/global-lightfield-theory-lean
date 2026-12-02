module
public import GlobalLightfieldTheory.Physical.MaxwellEnergy
public import GlobalLightfieldTheory.Physical.MaxwellFourier
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section
noncomputable section

namespace GlobalLightfieldTheory

/-- A finite Fourier mode stores its electric and magnetic energy vectors. -/
abbrev ModeState := EnergyVector3 × EnergyVector3

/-- The coupled frequency-domain Maxwell symbol for one real wave vector. -/
def fourierModeOperator (ω : Real) (ε μ : ℂ) (k : Fin 3 -> Real) :
    ModeState→ₗ[ℂ] ModeState where
  toFun state :=
    (maxwellEnergyResidualE ω (scalarConstitutive ε) state.1 (fourierCurl k state.2),
     maxwellEnergyResidualH ω (scalarConstitutive μ) state.2 (fourierCurl k state.1))
  map_add' x y := by
    apply Prod.ext
    · ext i
      fin_cases i <;>
        simp [maxwellEnergyResidualE, scalarConstitutive, fourierCurl] <;> ring
    · ext i
      fin_cases i <;>
        simp [maxwellEnergyResidualH, scalarConstitutive, fourierCurl] <;> ring
  map_smul' c x := by
    apply Prod.ext
    · ext i
      fin_cases i <;>
        simp [maxwellEnergyResidualE, scalarConstitutive, fourierCurl] <;> ring
    · ext i
      fin_cases i <;>
        simp [maxwellEnergyResidualH, scalarConstitutive, fourierCurl] <;> ring

/-- The Fourier curl identity cancels the discrete Maxwell Green defect. -/
theorem fourierMode_green (k : Fin 3 -> Real) (E H : EnergyVector3) :
    maxwellGreenDefect E H (fourierCurl k E) (fourierCurl k H) = 0 := by
  unfold maxwellGreenDefect
  rw [fourierCurl_inner_re_swap k E H]
  ring

/-- A zero output of a lossy mode operator has zero electric and magnetic fields. -/
theorem fourierModeOperator_eq_zero {ω α : Real} (hω : 0 < ω)
    (hα : 0 < α) (ε μ : ℂ) (hε : α <= ε.im)
    (hμ : α <= μ.im) (k : Fin 3 -> Real) (state : ModeState)
    (hzero : fourierModeOperator ω ε μ k state = 0) : state = 0 := by
  rcases state with ⟨E, H⟩
  change
    (maxwellEnergyResidualE ω (scalarConstitutive ε) E (fourierCurl k H),
     maxwellEnergyResidualH ω (scalarConstitutive μ) H (fourierCurl k E)) = (0, 0) at hzero
  have hEres :
      maxwellEnergyResidualE ω (scalarConstitutive ε) E (fourierCurl k H) = 0 := by
    simpa using congrArg Prod.fst hzero
  have hHres :
      maxwellEnergyResidualH ω (scalarConstitutive μ) H (fourierCurl k E) = 0 := by
    simpa using congrArg Prod.snd hzero
  have hE_loss : LossyConstitutive
      (scalarConstitutive ε : EnergyVector3→L[ℂ] EnergyVector3) α :=
    scalarConstitutive_loss (X := EnergyVector3) ε α hε
  have hH_loss : LossyConstitutive
      (scalarConstitutive μ : EnergyVector3→L[ℂ] EnergyVector3) α :=
    scalarConstitutive_loss (X := EnergyVector3) μ α hμ
  have hgreen := fourierMode_green k E H
  have hbound := maxwell_loss_energy_bound ω α hω hα
    (scalarConstitutive ε) (scalarConstitutive μ) hE_loss hH_loss
    E H (fourierCurl k E) (fourierCurl k H) hgreen
  have hden : ω * α ≠ 0 := ne_of_gt (mul_pos hω hα)
  have hnorm_le : maxwellPairNorm E H <= 0 := by
    simpa [hEres, hHres, hden, maxwellPairNorm] using hbound
  have hnorm : maxwellPairNorm E H = 0 :=
    le_antisymm hnorm_le (maxwellPairNorm_nonneg E H)
  have hsum : ‖E‖ ^ 2 + ‖H‖ ^ 2 = 0 := by
    rw [← maxwellPairNorm_sq E H, hnorm]
    simp
  have hE_sq : ‖E‖ ^ 2 = 0 := by
    nlinarith [hsum, sq_nonneg (‖H‖)]
  have hH_sq : ‖H‖ ^ 2 = 0 := by
    nlinarith [hsum, sq_nonneg (‖E‖)]
  have hE_norm : ‖E‖ = 0 := by
    nlinarith [hE_sq, norm_nonneg E]
  have hH_norm : ‖H‖ = 0 := by
    nlinarith [hH_sq, norm_nonneg H]
  have hE_zero : E = 0 := norm_eq_zero.mp hE_norm
  have hH_zero : H = 0 := norm_eq_zero.mp hH_norm
  simp [hE_zero, hH_zero]

/-- Strict loss makes the finite-dimensional Maxwell mode operator injective. -/
theorem fourierModeOperator_injective (ω α : Real) (hω : 0 < ω)
    (hα : 0 < α) (ε μ : ℂ) (hε : α <= ε.im)
    (hμ : α <= μ.im) (k : Fin 3 -> Real) :
    Function.Injective (fourierModeOperator ω ε μ k) := by
  intro x y hxy
  apply sub_eq_zero.mp
  have hzero : fourierModeOperator ω ε μ k (x - y) = 0 := by
    rw [map_sub, hxy, sub_self]
  exact fourierModeOperator_eq_zero hω hα ε μ hε hμ k (x - y) hzero

/-- The mode operator is bijective in finite dimension, with its inverse derived from loss. -/
noncomputable def fourierModeEquiv (ω α : Real) (hω : 0 < ω)
    (hα : 0 < α) (ε μ : ℂ) (hε : α <= ε.im)
    (hμ : α <= μ.im) (k : Fin 3 -> Real) :
    ModeState≃ₗ[ℂ] ModeState :=
  LinearEquiv.ofBijective (fourierModeOperator ω ε μ k)
    ⟨fourierModeOperator_injective ω α hω hα ε μ hε hμ k,
     LinearMap.surjective_of_injective
       (fourierModeOperator_injective ω α hω hα ε μ hε hμ k)⟩

/-- Solve one lossy three-dimensional Fourier Maxwell mode. -/
noncomputable def fourierModeSolver (ω α : Real) (hω : 0 < ω)
    (hα : 0 < α) (ε μ : ℂ) (hε : α <= ε.im)
    (hμ : α <= μ.im) (k : Fin 3 -> Real) (source : ModeState) : ModeState :=
  (fourierModeEquiv ω α hω hα ε μ hε hμ k).symm source

/-- The constructed inverse solves the exact coupled mode equation. -/
theorem fourierModeSolver_solves (ω α : Real) (hω : 0 < ω)
    (hα : 0 < α) (ε μ : ℂ) (hε : α <= ε.im)
    (hμ : α <= μ.im) (k : Fin 3 -> Real) (source : ModeState) :
    fourierModeOperator ω ε μ k
      (fourierModeSolver ω α hω hα ε μ hε hμ k source) = source := by
  exact (fourierModeEquiv ω α hω hα ε μ hε hμ k).apply_symm_apply source

/-- Uniform energy estimate for the inverse, independent of the wave vector. -/
theorem fourierModeSolver_energy_bound (ω α : Real) (hω : 0 < ω)
    (hα : 0 < α) (ε μ : ℂ) (hε : α <= ε.im)
    (hμ : α <= μ.im) (k : Fin 3 -> Real) (source : ModeState) :
    maxwellPairNorm
        (fourierModeSolver ω α hω hα ε μ hε hμ k source).1
        (fourierModeSolver ω α hω hα ε μ hε hμ k source).2 <=
      maxwellPairNorm source.1 source.2 / (ω * α) := by
  let E := (fourierModeSolver ω α hω hα ε μ hε hμ k source).1
  let H := (fourierModeSolver ω α hω hα ε μ hε hμ k source).2
  change maxwellPairNorm E H <= maxwellPairNorm source.1 source.2 / (ω * α)
  have hsolve : fourierModeOperator ω ε μ k (E, H) = source := by
    simpa [E, H] using
      fourierModeSolver_solves ω α hω hα ε μ hε hμ k source
  have hEres :
      maxwellEnergyResidualE ω (scalarConstitutive ε) E (fourierCurl k H) = source.1 := by
    have h := congrArg Prod.fst hsolve
    simpa [fourierModeOperator] using h
  have hHres :
      maxwellEnergyResidualH ω (scalarConstitutive μ) H (fourierCurl k E) = source.2 := by
    have h := congrArg Prod.snd hsolve
    simpa [fourierModeOperator] using h
  have hE_loss : LossyConstitutive
      (scalarConstitutive ε : EnergyVector3→L[ℂ] EnergyVector3) α :=
    scalarConstitutive_loss (X := EnergyVector3) ε α hε
  have hH_loss : LossyConstitutive
      (scalarConstitutive μ : EnergyVector3→L[ℂ] EnergyVector3) α :=
    scalarConstitutive_loss (X := EnergyVector3) μ α hμ
  have hgreen := fourierMode_green k E H
  have hbound := maxwell_loss_energy_bound ω α hω hα
    (scalarConstitutive ε) (scalarConstitutive μ) hE_loss hH_loss
    E H (fourierCurl k E) (fourierCurl k H) hgreen
  simpa [hEres, hHres] using hbound

private theorem maxwellPairNorm_fst_le (E H : EnergyVector3) :
    ‖E‖ <= maxwellPairNorm E H := by
  have hE : 0 <= ‖E‖ := norm_nonneg E
  have hp : 0 <= maxwellPairNorm E H := maxwellPairNorm_nonneg E H
  apply (sq_le_sq₀ hE hp).mp
  rw [maxwellPairNorm_sq]
  nlinarith [sq_nonneg (‖H‖)]

private theorem maxwellPairNorm_snd_le (E H : EnergyVector3) :
    ‖H‖ <= maxwellPairNorm E H := by
  have hH : 0 <= ‖H‖ := norm_nonneg H
  have hp : 0 <= maxwellPairNorm E H := maxwellPairNorm_nonneg E H
  apply (sq_le_sq₀ hH hp).mp
  rw [maxwellPairNorm_sq]
  nlinarith [sq_nonneg (‖E‖)]

private theorem maxwellPairNorm_le_norm_add (E H : EnergyVector3) :
    maxwellPairNorm E H <= ‖E‖ + ‖H‖ := by
  have hp : 0 <= maxwellPairNorm E H := maxwellPairNorm_nonneg E H
  have hsum : 0 <= ‖E‖ + ‖H‖ := by positivity
  apply (sq_le_sq₀ hp hsum).mp
  rw [maxwellPairNorm_sq]
  nlinarith [mul_nonneg (norm_nonneg E) (norm_nonneg H)]

/-- The electric component obeys the same k-independent source bound. -/
theorem fourierModeSolver_fst_bound (ω α : Real) (hω : 0 < ω)
    (hα : 0 < α) (ε μ : ℂ) (hε : α <= ε.im)
    (hμ : α <= μ.im) (k : Fin 3 -> Real) (source : ModeState) :
    ‖(fourierModeSolver ω α hω hα ε μ hε hμ k source).1‖ <=
      (‖source.1‖ + ‖source.2‖) / (ω * α) := by
  have henergy := fourierModeSolver_energy_bound ω α hω hα ε μ
    hε hμ k source
  have hsource := maxwellPairNorm_le_norm_add source.1 source.2
  have hdiv : maxwellPairNorm source.1 source.2 / (ω * α) <=
      (‖source.1‖ + ‖source.2‖) / (ω * α) :=
    div_le_div_of_nonneg_right hsource (mul_nonneg hω.le hα.le)
  exact le_trans (maxwellPairNorm_fst_le _ _) (le_trans henergy hdiv)

/-- The magnetic component obeys the same k-independent source bound. -/
theorem fourierModeSolver_snd_bound (ω α : Real) (hω : 0 < ω)
    (hα : 0 < α) (ε μ : ℂ) (hε : α <= ε.im)
    (hμ : α <= μ.im) (k : Fin 3 -> Real) (source : ModeState) :
    ‖(fourierModeSolver ω α hω hα ε μ hε hμ k source).2‖ <=
      (‖source.1‖ + ‖source.2‖) / (ω * α) := by
  have henergy := fourierModeSolver_energy_bound ω α hω hα ε μ
    hε hμ k source
  have hsource := maxwellPairNorm_le_norm_add source.1 source.2
  have hdiv : maxwellPairNorm source.1 source.2 / (ω * α) <=
      (‖source.1‖ + ‖source.2‖) / (ω * α) :=
    div_le_div_of_nonneg_right hsource (mul_nonneg hω.le hα.le)
  exact le_trans (maxwellPairNorm_snd_le _ _) (le_trans henergy hdiv)

end GlobalLightfieldTheory
