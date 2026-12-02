module
public import GlobalLightfieldTheory.Identifiability.ActualModeObservation
@[expose] public section
noncomputable section
namespace GlobalLightfieldTheory

private theorem coefficient_budget_divide (ω m M C u t de dh d : ℝ)
    (hω : 0 < ω) (hm : 0 < m) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (ht : 0 ≤ t) (hu : m ≤ u) (he : de ≤ d) (hh : dh ≤ d)
    (hbound : ω * u * t ≤ C * dh + ω * M * de) :
    t ≤ ((C + ω * M) / (ω * m)) * d := by
  have hl : (ω * m) * t ≤ (ω * u) * t :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu hω.le) ht
  have hr : C * dh + ω * M * de ≤ (C + ω * M) * d := by
    calc
      C * dh + ω * M * de ≤ C * d + ω * M * d :=
        add_le_add (mul_le_mul_of_nonneg_left hh hC)
          (mul_le_mul_of_nonneg_left he (mul_nonneg hω.le hM))
      _ = (C + ω * M) * d := by ring
  have hb : t ≤ ((C + ω * M) * d) / (ω * m) := by
    apply (le_div_iff₀ (mul_pos hω hm)).mpr
    simpa only [mul_comm] using hl.trans (hbound.trans hr)
  calc
    t ≤ ((C + ω * M) * d) / (ω * m) := hb
    _ = ((C + ω * M) / (ω * m)) * d := by ring

/-- Explicit coefficient inverse constant from known mode curl, material ranges,
and nonvanishing-excitation lower bounds. The observation is the actual full-complex
Maxwell solution, not arbitrary aperture intensity. -/
theorem excitedMode_coefficient_stability (ω α mE mH Mε Mμ : ℝ)
    (hω : 0 < ω) (hα : 0 < α) (hmE : 0 < mE) (hmH : 0 < mH)
    (k : Fin 3 → ℝ) (source : ModeState)
    (p q : ExcitedModeMaterial ω α hω hα k source)
    (hpE : mE ≤ ‖(excitedModeObservation ω α hω hα k source p).1‖)
    (hpH : mH ≤ ‖(excitedModeObservation ω α hω hα k source p).2‖)
    (hqε : ‖q.val.val.1‖ ≤ Mε) (hqμ : ‖q.val.val.2‖ ≤ Mμ) :
    ‖q.val.val - p.val.val‖ ≤
      max ((‖fourierCurlContinuous k‖ + ω * Mε) / (ω * mE))
        ((‖fourierCurlContinuous k‖ + ω * Mμ) / (ω * mH)) *
      ‖excitedModeObservation ω α hω hα k source q -
        excitedModeObservation ω α hω hα k source p‖ := by
  let F := excitedModeObservation ω α hω hα k source
  let d := ‖F q - F p‖
  have hde : ‖(F q).1 - (F p).1‖ ≤ d := by
    change ‖(F q).1 - (F p).1‖ ≤ max ‖(F q).1 - (F p).1‖ ‖(F q).2 - (F p).2‖
    exact le_max_left _ _
  have hdh : ‖(F q).2 - (F p).2‖ ≤ d := by
    change ‖(F q).2 - (F p).2‖ ≤ max ‖(F q).1 - (F p).1‖ ‖(F q).2 - (F p).2‖
    exact le_max_right _ _
  have he := fourier_maxwell_scalar_e_coefficient_bound ω hω k p.val.val.1 q.val.val.1
    (F p).1 (F q).1 (F p).2 (F q).2 source.1
    (lossyModeObservation_residualE ω α hω hα k source p.val)
    (lossyModeObservation_residualE ω α hω hα k source q.val)
  have hh := fourier_maxwell_scalar_h_coefficient_bound ω hω k p.val.val.2 q.val.val.2
    (F p).2 (F q).2 (F p).1 (F q).1 source.2
    (lossyModeObservation_residualH ω α hω hα k source p.val)
    (lossyModeObservation_residualH ω α hω hα k source q.val)
  have he' : ω * ‖(F p).1‖ * ‖q.val.val.1 - p.val.val.1‖ ≤
      ‖fourierCurlContinuous k‖ * ‖(F q).2 - (F p).2‖ + ω * Mε * ‖(F q).1 - (F p).1‖ :=
    he.trans (add_le_add (fourierCurl_difference_bound k (F q).2 (F p).2)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqε hω.le) (norm_nonneg _)))
  have hh' : ω * ‖(F p).2‖ * ‖q.val.val.2 - p.val.val.2‖ ≤
      ‖fourierCurlContinuous k‖ * ‖(F q).1 - (F p).1‖ + ω * Mμ * ‖(F q).2 - (F p).2‖ :=
    hh.trans (add_le_add (fourierCurl_difference_bound k (F q).1 (F p).1)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqμ hω.le) (norm_nonneg _)))
  have heL := coefficient_budget_divide ω mE Mε ‖fourierCurlContinuous k‖ ‖(F p).1‖
    ‖q.val.val.1 - p.val.val.1‖ ‖(F q).1 - (F p).1‖ ‖(F q).2 - (F p).2‖ d
    hω hmE (norm_nonneg _) ((norm_nonneg _).trans hqε) (norm_nonneg _) hpE hde hdh he'
  have hhL := coefficient_budget_divide ω mH Mμ ‖fourierCurlContinuous k‖ ‖(F p).2‖
    ‖q.val.val.2 - p.val.val.2‖ ‖(F q).2 - (F p).2‖ ‖(F q).1 - (F p).1‖ d
    hω hmH (norm_nonneg _) ((norm_nonneg _).trans hqμ) (norm_nonneg _) hpH hdh hde hh'
  change max ‖q.val.val.1 - p.val.val.1‖ ‖q.val.val.2 - p.val.val.2‖ ≤ _
  apply max_le_iff.mpr
  constructor
  · exact heL.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · exact hhL.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

/-- A stable decoder exists on every declared bounded, sufficiently excited parameter
class. The Lipschitz constant is derived above, not supplied as an inverse hypothesis. -/
theorem excitedMode_stable_decoder_on (ω α mE mH Mε Mμ : ℝ)
    (hω : 0 < ω) (hα : 0 < α) (hmE : 0 < mE) (hmH : 0 < mH)
    (k : Fin 3 → ℝ) (source : ModeState)
    (A : Set (ExcitedModeMaterial ω α hω hα k source))
    (hA : ∀ p ∈ A,
      mE ≤ ‖(excitedModeObservation ω α hω hα k source p).1‖ ∧
      mH ≤ ‖(excitedModeObservation ω α hω hα k source p).2‖ ∧
      ‖p.val.val.1‖ ≤ Mε ∧ ‖p.val.val.2‖ ≤ Mμ) :
    ∃ D : ModeState → ℂ × ℂ,
      (∀ p : A, D (excitedModeObservation ω α hω hα k source p.val) = p.val.val.val) ∧
      (∀ u v : ModeState,
        u ∈ Set.range (fun p : A => excitedModeObservation ω α hω hα k source p.val) →
        v ∈ Set.range (fun p : A => excitedModeObservation ω α hω hα k source p.val) →
        dist (D u) (D v) ≤
          max ((‖fourierCurlContinuous k‖ + ω * Mε) / (ω * mE))
            ((‖fourierCurlContinuous k‖ + ω * Mμ) / (ω * mH)) * dist u v) := by
  let F := fun p : A => excitedModeObservation ω α hω hα k source p.val
  let P := fun p : A => p.val.val.val
  let C := max ((‖fourierCurlContinuous k‖ + ω * Mε) / (ω * mE))
    ((‖fourierCurlContinuous k‖ + ω * Mμ) / (ω * mH))
  have hf : FiberConstant F P := by
    intro p q hpq
    exact excitedMode_fiberConstant ω α hω hα k source p.val q.val hpq
  refine ⟨fiberDecoder F P, fiberDecoder_apply F P hf, ?_⟩
  intro u v hu hv
  apply decoder_stable_on_range F P C hf ?_ hu hv
  intro p q
  have hp := hA p.val p.property
  have hq := hA q.val q.property
  have hb := excitedMode_coefficient_stability ω α mE mH Mε Mμ hω hα hmE hmH
    k source q.val p.val hq.1 hq.2.1 hp.2.2.1 hp.2.2.2
  simpa only [dist_eq_norm] using hb

end GlobalLightfieldTheory
