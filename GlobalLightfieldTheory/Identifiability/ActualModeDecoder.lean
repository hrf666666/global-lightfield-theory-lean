module
public import GlobalLightfieldTheory.Identifiability.ActualModeStability
@[expose] public section
noncomputable section
namespace GlobalLightfieldTheory

/-- Explicit rational constitutive decoder from a known full complex mode and source.
Zero denominators are totalized by Lean outside the valid excited observation range. -/
def fullModeMaterialDecoder (ω : ℝ) (k : Fin 3 → ℝ) (source u : ModeState) : ℂ × ℂ :=
  (inner ℂ u.1 (-fourierCurl k u.2 - source.1) /
      ((Complex.I * (ω : ℂ)) * inner ℂ u.1 u.1),
   inner ℂ u.2 (fourierCurl k u.1 - source.2) /
      ((Complex.I * (ω : ℂ)) * inner ℂ u.2 u.2))

/-- The explicit decoder follows by solving the actual Maxwell equations, not by
assuming target injectivity or a decoder. -/
theorem fullModeMaterialDecoder_of_equations (ω : ℝ) (hω : 0 < ω)
    (k : Fin 3 → ℝ) (source : ModeState) (ε μ : ℂ) (E H : EnergyVector3)
    (hE : E ≠ 0) (hH : H ≠ 0)
    (heqE : maxwellEnergyResidualE ω (scalarConstitutive ε) E (fourierCurl k H) = source.1)
    (heqH : maxwellEnergyResidualH ω (scalarConstitutive μ) H (fourierCurl k E) = source.2) :
    fullModeMaterialDecoder ω k source (E, H) = (ε, μ) := by
  have hc : Complex.I * (ω : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hω.ne')
  have hee : inner ℂ E E ≠ 0 := (inner_self_ne_zero (𝕜 := ℂ)).mpr hE
  have hhh : inner ℂ H H ≠ 0 := (inner_self_ne_zero (𝕜 := ℂ)).mpr hH
  have he : -fourierCurl k H - (Complex.I * (ω : ℂ) * ε) • E = source.1 := by
    simpa only [maxwellEnergyResidualE, scalarConstitutive, smul_apply,
      ContinuousLinearMap.id_apply, smul_smul] using heqE
  have hh : fourierCurl k E - (Complex.I * (ω : ℂ) * μ) • H = source.2 := by
    simpa only [maxwellEnergyResidualH, scalarConstitutive, smul_apply,
      ContinuousLinearMap.id_apply, smul_smul] using heqH
  have hnE : -fourierCurl k H - source.1 = (Complex.I * (ω : ℂ) * ε) • E := by
    rw [← he]
    abel
  have hnH : fourierCurl k E - source.2 = (Complex.I * (ω : ℂ) * μ) • H := by
    rw [← hh]
    abel
  apply Prod.ext
  · change inner ℂ E (-fourierCurl k H - source.1) /
      ((Complex.I * (ω : ℂ)) * inner ℂ E E) = ε
    rw [hnE, inner_smul_right]
    apply (div_eq_iff (mul_ne_zero hc hee)).mpr
    ring
  · change inner ℂ H (fourierCurl k E - source.2) /
      ((Complex.I * (ω : ℂ)) * inner ℂ H H) = μ
    rw [hnH, inner_smul_right]
    apply (div_eq_iff (mul_ne_zero hc hhh)).mpr
    ring

theorem fullModeMaterialDecoder_on_excited (ω α : ℝ) (hω : 0 < ω) (hα : 0 < α)
    (k : Fin 3 → ℝ) (source : ModeState)
    (p : ExcitedModeMaterial ω α hω hα k source) :
    fullModeMaterialDecoder ω k source (excitedModeObservation ω α hω hα k source p) = p.val.val :=
  fullModeMaterialDecoder_of_equations ω hω k source p.val.val.1 p.val.val.2
    (excitedModeObservation ω α hω hα k source p).1
    (excitedModeObservation ω α hω hα k source p).2 p.property.1 p.property.2
    (lossyModeObservation_residualE ω α hω hα k source p.val)
    (lossyModeObservation_residualH ω α hω hα k source p.val)

/-- The explicit rational decoder has the derived global Lipschitz constant on the
observed range of any declared bounded and sufficiently excited material class. -/
theorem fullModeMaterialDecoder_stable_on (ω α mE mH Mε Mμ : ℝ)
    (hω : 0 < ω) (hα : 0 < α) (hmE : 0 < mE) (hmH : 0 < mH)
    (k : Fin 3 → ℝ) (source : ModeState)
    (A : Set (ExcitedModeMaterial ω α hω hα k source))
    (hA : ∀ p ∈ A,
      mE ≤ ‖(excitedModeObservation ω α hω hα k source p).1‖ ∧
      mH ≤ ‖(excitedModeObservation ω α hω hα k source p).2‖ ∧
      ‖p.val.val.1‖ ≤ Mε ∧ ‖p.val.val.2‖ ≤ Mμ)
    {u v : ModeState}
    (hu : u ∈ Set.range (fun p : A => excitedModeObservation ω α hω hα k source p.val))
    (hv : v ∈ Set.range (fun p : A => excitedModeObservation ω α hω hα k source p.val)) :
    dist (fullModeMaterialDecoder ω k source u) (fullModeMaterialDecoder ω k source v) ≤
      max ((‖fourierCurlContinuous k‖ + ω * Mε) / (ω * mE))
        ((‖fourierCurlContinuous k‖ + ω * Mμ) / (ω * mH)) * dist u v := by
  obtain ⟨p, rfl⟩ := hu
  obtain ⟨q, rfl⟩ := hv
  rw [fullModeMaterialDecoder_on_excited, fullModeMaterialDecoder_on_excited]
  have hp := hA p.val p.property
  have hq := hA q.val q.property
  have he := excitedMode_coefficient_stability ω α mE mH Mε Mμ hω hα hmE hmH
    k source q.val p.val hq.1 hq.2.1 hp.2.2.1 hp.2.2.2
  simpa only [dist_eq_norm] using he

end GlobalLightfieldTheory
