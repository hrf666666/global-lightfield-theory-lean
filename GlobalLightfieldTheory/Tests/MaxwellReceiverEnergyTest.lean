module
public import GlobalLightfieldTheory.Analysis.MaxwellReceiverEnergy
@[expose] public section
noncomputable section
namespace GlobalLightfieldTheory.Tests.MaxwellReceiverEnergy
open GlobalLightfieldTheory

section Forward
variable {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
  [NormedSpace ℂ X] [NormedSpace ℂ Y]

example (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (ME MH : X →L[ℂ] Y) (E H : X) :
    ‖ME E + MH H‖ ≤ Real.sqrt (‖ME‖ ^ 2 / a + ‖MH‖ ^ 2 / b) *
      maxwellWeightedNorm a b E H := by
  simpa only [maxwellReceiverGain] using
    maxwell_receiver_weighted_bound a b ha hb ME MH E H

example (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (ME MH : X →L[ℂ] Y) (E₀ H₀ E₁ H₁ : X) :
    ‖(ME E₁ + MH H₁) - (ME E₀ + MH H₀)‖ ≤
      maxwellReceiverGain a b ME MH * maxwellWeightedNorm a b (E₁ - E₀) (H₁ - H₀) :=
  maxwell_receiver_difference_bound a b ha hb ME MH E₀ H₀ E₁ H₁

example (a b : ℝ) :
    maxwellReceiverGain a b (0 : X →L[ℂ] Y) (0 : X →L[ℂ] Y) = 0 := by
  simp [maxwellReceiverGain]

example (a b δ : ℝ) (ha : 0 < a) (hb : 0 < b)
    (ME MH : X →L[ℂ] Y) (E₀ H₀ E₁ H₁ : X)
    (herror : maxwellWeightedNorm a b (E₁ - E₀) (H₁ - H₀) ≤ δ) :
    ‖(ME E₁ + MH H₁) - (ME E₀ + MH H₀)‖ ≤ maxwellReceiverGain a b ME MH * δ :=
  maxwell_receiver_error_of_weighted_error a b δ ha hb ME MH E₀ H₀ E₁ H₁ herror
end Forward

example (z w : ℂ) :
    ‖z + w‖ ≤ Real.sqrt 2 * maxwellWeightedNorm 1 1 z w := by
  have h := maxwell_receiver_weighted_bound 1 1 (by norm_num) (by norm_num)
    (ContinuousLinearMap.id ℂ ℂ) (ContinuousLinearMap.id ℂ ℂ) z w
  norm_num [maxwellReceiverGain] at h
  exact h

/-- A strict-loss example with actual scalar constitutive maps and zero curl outputs. -/
example (ME MH : ℂ →L[ℂ] ℂ) (z w : ℂ) :
    ‖ME z + MH w‖ ≤ (maxwellReceiverGain 1 1 ME MH / 2) *
      maxwellDualResidualNorm 1 1
        (maxwellEnergyResidualE 2 (scalarConstitutive Complex.I) z 0)
        (maxwellEnergyResidualH 2 (scalarConstitutive Complex.I) w 0) := by
  have hloss : LossyConstitutive (scalarConstitutive Complex.I : ℂ →L[ℂ] ℂ) 1 :=
    scalarConstitutive_loss Complex.I 1 (by norm_num)
  exact maxwell_receiver_residual_bound 2 1 1 (by norm_num) (by norm_num) (by norm_num)
    (scalarConstitutive Complex.I) (scalarConstitutive Complex.I) hloss hloss
    ME MH z w 0 0 (by simp [maxwellGreenDefect])

section Residual
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

example (ω a b η : ℝ) (hω : 0 < ω) (ha : 0 < a) (hb : 0 < b)
    (ε μ : X →L[ℂ] X) (hε : LossyConstitutive ε a) (hμ : LossyConstitutive μ b)
    (ME MH : X →L[ℂ] Y)
    (E₀ H₀ curlE₀ curlH₀ E₁ H₁ curlE₁ curlH₁ sourceE sourceH : X)
    (hexactE : maxwellEnergyResidualE ω ε E₀ curlH₀ = sourceE)
    (hexactH : maxwellEnergyResidualH ω μ H₀ curlE₀ = sourceH)
    (hGreen : maxwellGreenDefect (E₁ - E₀) (H₁ - H₀)
      (curlE₁ - curlE₀) (curlH₁ - curlH₀) = 0)
    (hresidual : maxwellDualResidualNorm a b
      (maxwellEnergyResidualE ω ε E₁ curlH₁ - sourceE)
      (maxwellEnergyResidualH ω μ H₁ curlE₁ - sourceH) ≤ η) :
    ‖(ME E₁ + MH H₁) - (ME E₀ + MH H₀)‖ ≤
      (Real.sqrt (‖ME‖ ^ 2 / a + ‖MH‖ ^ 2 / b) / ω) * η := by
  simpa only [maxwellReceiverGain] using
    maxwell_receiver_error_of_residual ω a b η hω ha hb ε μ hε hμ ME MH
      E₀ H₀ curlE₀ curlH₀ E₁ H₁ curlE₁ curlH₁ sourceE sourceH
      hexactE hexactH hGreen hresidual
end Residual

section Intensity
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

example (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (ME MH : X →L[ℂ] ℂ) (E₀ H₀ E₁ H₁ : X) :
    |Complex.normSq (ME E₁ + MH H₁) - Complex.normSq (ME E₀ + MH H₀)| ≤
      (‖ME E₁ + MH H₁‖ + ‖ME E₀ + MH H₀‖) *
        (maxwellReceiverGain a b ME MH *
          maxwellWeightedNorm a b (E₁ - E₀) (H₁ - H₀)) :=
  maxwell_receiver_coherent_intensity_difference_bound a b ha hb ME MH E₀ H₀ E₁ H₁
end Intensity

end GlobalLightfieldTheory.Tests.MaxwellReceiverEnergy
#print axioms GlobalLightfieldTheory.maxwell_receiver_weighted_bound
#print axioms GlobalLightfieldTheory.maxwell_receiver_difference_bound
#print axioms GlobalLightfieldTheory.maxwell_receiver_error_of_residual
#print axioms GlobalLightfieldTheory.maxwell_receiver_coherent_intensity_error_of_residual
