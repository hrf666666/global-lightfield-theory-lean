module
public import GlobalLightfieldTheory.Analysis.MaxwellEnergyBridge
public import GlobalLightfieldTheory.Analysis.IntensityBridge
@[expose] public section
noncomputable section
namespace GlobalLightfieldTheory

section Forward
variable {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
  [NormedSpace ℂ X] [NormedSpace ℂ Y]

/-- A forward receiver gain obtained from its two operator norms and the energy weights. -/
def maxwellReceiverGain (a b : ℝ) (ME MH : X →L[ℂ] Y) : ℝ :=
  Real.sqrt (‖ME‖ ^ 2 / a + ‖MH‖ ^ 2 / b)

theorem maxwellReceiverGain_nonneg (a b : ℝ) (ME MH : X →L[ℂ] Y) :
    0 ≤ maxwellReceiverGain a b ME MH := Real.sqrt_nonneg _

/-- A bounded two-channel receiver acts continuously in the weighted Maxwell energy norm.
The estimate concerns forward field-to-data propagation, not material identification. -/
theorem maxwell_receiver_weighted_bound (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (ME MH : X →L[ℂ] Y) (E H : X) :
    ‖ME E + MH H‖ ≤ maxwellReceiverGain a b ME MH * maxwellWeightedNorm a b E H := by
  have hc : ‖E‖ * ‖ME‖ + ‖H‖ * ‖MH‖ ≤
      maxwellWeightedNorm a b E H * maxwellReceiverGain a b ME MH := by
    simpa only [maxwellWeightedNorm, maxwellDualResidualNorm, maxwellReceiverGain, norm_norm]
      using maxwell_weighted_cauchy (X := ℝ) a b ha hb ‖E‖ ‖H‖ ‖ME‖ ‖MH‖
  calc
    ‖ME E + MH H‖ ≤ ‖ME E‖ + ‖MH H‖ := norm_add_le _ _
    _ ≤ ‖ME‖ * ‖E‖ + ‖MH‖ * ‖H‖ := add_le_add (ME.le_opNorm E) (MH.le_opNorm H)
    _ = ‖E‖ * ‖ME‖ + ‖H‖ * ‖MH‖ := by ring
    _ ≤ maxwellWeightedNorm a b E H * maxwellReceiverGain a b ME MH := hc
    _ = maxwellReceiverGain a b ME MH * maxwellWeightedNorm a b E H := mul_comm _ _

/-- The same two-channel receiver controls differences in a common weighted energy norm. -/
theorem maxwell_receiver_difference_bound (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (ME MH : X →L[ℂ] Y) (E₀ H₀ E₁ H₁ : X) :
    ‖(ME E₁ + MH H₁) - (ME E₀ + MH H₀)‖ ≤
      maxwellReceiverGain a b ME MH * maxwellWeightedNorm a b (E₁ - E₀) (H₁ - H₀) := by
  have hd : (ME E₁ + MH H₁) - (ME E₀ + MH H₀) =
      ME (E₁ - E₀) + MH (H₁ - H₀) := by
    simp only [map_sub]
    abel
  rw [hd]
  exact maxwell_receiver_weighted_bound a b ha hb ME MH (E₁ - E₀) (H₁ - H₀)

/-- Propagate any proved weighted field error to the receiver outputs. -/
theorem maxwell_receiver_error_of_weighted_error (a b δ : ℝ) (ha : 0 < a) (hb : 0 < b)
    (ME MH : X →L[ℂ] Y) (E₀ H₀ E₁ H₁ : X)
    (herror : maxwellWeightedNorm a b (E₁ - E₀) (H₁ - H₀) ≤ δ) :
    ‖(ME E₁ + MH H₁) - (ME E₀ + MH H₀)‖ ≤ maxwellReceiverGain a b ME MH * δ := by
  exact (maxwell_receiver_difference_bound a b ha hb ME MH E₀ H₀ E₁ H₁).trans
    (mul_le_mul_of_nonneg_left herror (maxwellReceiverGain_nonneg a b ME MH))
end Forward

section Coherent
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Coherent scalar intensity errors retain the sum of the two amplitude magnitudes. -/
theorem maxwell_receiver_coherent_intensity_difference_bound (a b : ℝ)
    (ha : 0 < a) (hb : 0 < b) (ME MH : X →L[ℂ] ℂ) (E₀ H₀ E₁ H₁ : X) :
    |Complex.normSq (ME E₁ + MH H₁) - Complex.normSq (ME E₀ + MH H₀)| ≤
      (‖ME E₁ + MH H₁‖ + ‖ME E₀ + MH H₀‖) *
        (maxwellReceiverGain a b ME MH *
          maxwellWeightedNorm a b (E₁ - E₀) (H₁ - H₀)) := by
  exact (coherent_intensity_difference_bound (ME E₁ + MH H₁) (ME E₀ + MH H₀)).trans
    (mul_le_mul_of_nonneg_left
      (maxwell_receiver_difference_bound a b ha hb ME MH E₀ H₀ E₁ H₁)
      (add_nonneg (norm_nonneg _) (norm_nonneg _)))
end Coherent

section Energy
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- Material loss and Green cancellation give an explicit receiver gain divided by frequency. -/
theorem maxwell_receiver_residual_bound (ω a b : ℝ)
    (hω : 0 < ω) (ha : 0 < a) (hb : 0 < b)
    (ε μ : X →L[ℂ] X) (hε : LossyConstitutive ε a) (hμ : LossyConstitutive μ b)
    (ME MH : X →L[ℂ] Y) (E H curlE curlH : X)
    (hGreen : maxwellGreenDefect E H curlE curlH = 0) :
    ‖ME E + MH H‖ ≤ (maxwellReceiverGain a b ME MH / ω) *
      maxwellDualResidualNorm a b (maxwellEnergyResidualE ω ε E curlH)
        (maxwellEnergyResidualH ω μ H curlE) := by
  calc
    ‖ME E + MH H‖ ≤ maxwellReceiverGain a b ME MH * maxwellWeightedNorm a b E H :=
      maxwell_receiver_weighted_bound a b ha hb ME MH E H
    _ ≤ maxwellReceiverGain a b ME MH *
        (maxwellDualResidualNorm a b (maxwellEnergyResidualE ω ε E curlH)
          (maxwellEnergyResidualH ω μ H curlE) / ω) :=
      mul_le_mul_of_nonneg_left
        (maxwell_weighted_loss_bound ω a b hω ha hb ε μ hε hμ E H curlE curlH hGreen)
        (maxwellReceiverGain_nonneg a b ME MH)
    _ = (maxwellReceiverGain a b ME MH / ω) *
        maxwellDualResidualNorm a b (maxwellEnergyResidualE ω ε E curlH)
          (maxwellEnergyResidualH ω μ H curlE) := by ring

/-- Exact and approximate fields must use the same constitutive maps and sources, with
Green cancellation on their difference. The receiver error is at most gain times η/ω. -/
theorem maxwell_receiver_error_of_residual (ω a b η : ℝ)
    (hω : 0 < ω) (ha : 0 < a) (hb : 0 < b)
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
      (maxwellReceiverGain a b ME MH / ω) * η := by
  have henergy := maxwell_weighted_approximation_error ω a b η hω ha hb ε μ hε hμ
    E₀ H₀ curlE₀ curlH₀ E₁ H₁ curlE₁ curlH₁ sourceE sourceH
    hexactE hexactH hGreen hresidual
  calc
    ‖(ME E₁ + MH H₁) - (ME E₀ + MH H₀)‖ ≤
        maxwellReceiverGain a b ME MH * (η / ω) :=
      maxwell_receiver_error_of_weighted_error a b (η / ω) ha hb ME MH E₀ H₀ E₁ H₁ henergy
    _ = (maxwellReceiverGain a b ME MH / ω) * η := by ring

/-- The residual-to-intensity consequence for a bounded coherent scalar receiver.
Its amplitude factor is explicit; it is not a linear intensity measurement model. -/
theorem maxwell_receiver_coherent_intensity_error_of_residual (ω a b η : ℝ)
    (hω : 0 < ω) (ha : 0 < a) (hb : 0 < b)
    (ε μ : X →L[ℂ] X) (hε : LossyConstitutive ε a) (hμ : LossyConstitutive μ b)
    (ME MH : X →L[ℂ] ℂ)
    (E₀ H₀ curlE₀ curlH₀ E₁ H₁ curlE₁ curlH₁ sourceE sourceH : X)
    (hexactE : maxwellEnergyResidualE ω ε E₀ curlH₀ = sourceE)
    (hexactH : maxwellEnergyResidualH ω μ H₀ curlE₀ = sourceH)
    (hGreen : maxwellGreenDefect (E₁ - E₀) (H₁ - H₀)
      (curlE₁ - curlE₀) (curlH₁ - curlH₀) = 0)
    (hresidual : maxwellDualResidualNorm a b
      (maxwellEnergyResidualE ω ε E₁ curlH₁ - sourceE)
      (maxwellEnergyResidualH ω μ H₁ curlE₁ - sourceH) ≤ η) :
    |Complex.normSq (ME E₁ + MH H₁) - Complex.normSq (ME E₀ + MH H₀)| ≤
      (‖ME E₁ + MH H₁‖ + ‖ME E₀ + MH H₀‖) *
        ((maxwellReceiverGain a b ME MH / ω) * η) := by
  exact (coherent_intensity_difference_bound (ME E₁ + MH H₁) (ME E₀ + MH H₀)).trans
    (mul_le_mul_of_nonneg_left
      (maxwell_receiver_error_of_residual ω a b η hω ha hb ε μ hε hμ ME MH
        E₀ H₀ curlE₀ curlH₀ E₁ H₁ curlE₁ curlH₁ sourceE sourceH
        hexactE hexactH hGreen hresidual)
      (add_nonneg (norm_nonneg _) (norm_nonneg _)))
end Energy
end GlobalLightfieldTheory
