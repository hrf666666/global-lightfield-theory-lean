module
public import GlobalLightfieldTheory.Analysis.PhaseContraction
public import GlobalLightfieldTheory.Analysis.MaxwellReceiverEnergy
@[expose] public section
noncomputable section
open MeasureTheory
namespace GlobalLightfieldTheory

/-- A computed phase-times-amplitude-derivative residual gives an L² Maxwell
field error. No residual norm budget or inverse norm is postulated. -/
theorem maxwell_phase_residual_error {P : Type*} [MeasurableSpace P] {ν : Measure P}
    (ω a b : ℝ) (hω : 0 < ω) (ha : 0 < a) (hb : 0 < b)
    (ε μ : MaxwellEnergyField P ν →L[ℂ] MaxwellEnergyField P ν)
    (hε : LossyConstitutive ε a) (hμ : LossyConstitutive μ b)
    (g : P → ℂ) (hg : AEStronglyMeasurable g ν) (hphase : ∀ᵐ x ∂ν, ‖g x‖ ≤ 1)
    (E₀ H₀ cE₀ cH₀ E₁ H₁ cE₁ cH₁ sourceE sourceH R S : MaxwellEnergyField P ν)
    (hexactE : maxwellEnergyResidualE ω ε E₀ cH₀ = sourceE)
    (hexactH : maxwellEnergyResidualH ω μ H₀ cE₀ = sourceH)
    (hGreen : maxwellGreenDefect (E₁ - E₀) (H₁ - H₀) (cE₁ - cE₀) (cH₁ - cH₀) = 0)
    (hresE : ∀ᵐ x ∂ν, (maxwellEnergyResidualE ω ε E₁ cH₁ - sourceE) x = g x • R x)
    (hresH : ∀ᵐ x ∂ν, (maxwellEnergyResidualH ω μ H₁ cE₁ - sourceH) x = g x • S x) :
    maxwellWeightedNorm a b (E₁ - E₀) (H₁ - H₀) ≤ maxwellDualResidualNorm a b R S / ω := by
  have hrE : maxwellEnergyResidualE ω ε E₁ cH₁ - sourceE = boundedPhaseL2 g hg hphase R := by
    apply Lp.ext
    filter_upwards [hresE, boundedPhaseL2_apply_ae g hg hphase R] with x hx hp
    exact hx.trans hp.symm
  have hrH : maxwellEnergyResidualH ω μ H₁ cE₁ - sourceH = boundedPhaseL2 g hg hphase S := by
    apply Lp.ext
    filter_upwards [hresH, boundedPhaseL2_apply_ae g hg hphase S] with x hx hp
    exact hx.trans hp.symm
  apply maxwell_weighted_approximation_error ω a b (maxwellDualResidualNorm a b R S)
    hω ha hb ε μ hε hμ E₀ H₀ cE₀ cH₀ E₁ H₁ cE₁ cH₁ sourceE sourceH hexactE hexactH hGreen
  rw [hrE, hrH]
  exact bounded_phase_dual_residual_le a b ha hb g hg hphase R S

/-- The corresponding bounded receiver error is a derived forward estimate;
it is not an inverse material-identification theorem. -/
theorem maxwell_phase_receiver_error {P Y : Type*} [MeasurableSpace P] {ν : Measure P}
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (ω a b : ℝ) (hω : 0 < ω) (ha : 0 < a) (hb : 0 < b)
    (ε μ : MaxwellEnergyField P ν →L[ℂ] MaxwellEnergyField P ν)
    (hε : LossyConstitutive ε a) (hμ : LossyConstitutive μ b)
    (ME MH : MaxwellEnergyField P ν →L[ℂ] Y)
    (g : P → ℂ) (hg : AEStronglyMeasurable g ν) (hphase : ∀ᵐ x ∂ν, ‖g x‖ ≤ 1)
    (E₀ H₀ cE₀ cH₀ E₁ H₁ cE₁ cH₁ sourceE sourceH R S : MaxwellEnergyField P ν)
    (hexactE : maxwellEnergyResidualE ω ε E₀ cH₀ = sourceE)
    (hexactH : maxwellEnergyResidualH ω μ H₀ cE₀ = sourceH)
    (hGreen : maxwellGreenDefect (E₁ - E₀) (H₁ - H₀) (cE₁ - cE₀) (cH₁ - cH₀) = 0)
    (hresE : ∀ᵐ x ∂ν, (maxwellEnergyResidualE ω ε E₁ cH₁ - sourceE) x = g x • R x)
    (hresH : ∀ᵐ x ∂ν, (maxwellEnergyResidualH ω μ H₁ cE₁ - sourceH) x = g x • S x) :
    ‖(ME E₁ + MH H₁) - (ME E₀ + MH H₀)‖ ≤
      (maxwellReceiverGain a b ME MH / ω) * maxwellDualResidualNorm a b R S := by
  have he := maxwell_phase_residual_error ω a b hω ha hb ε μ hε hμ
    g hg hphase E₀ H₀ cE₀ cH₀ E₁ H₁ cE₁ cH₁ sourceE sourceH R S
    hexactE hexactH hGreen hresE hresH
  have hr := maxwell_receiver_error_of_weighted_error a b
    (maxwellDualResidualNorm a b R S / ω) ha hb ME MH E₀ H₀ E₁ H₁ he
  convert hr using 1; ring

end GlobalLightfieldTheory
