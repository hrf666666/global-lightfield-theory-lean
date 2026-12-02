module
public import GlobalLightfieldTheory.Physical.MaxwellFourierGraph
@[expose] public section
noncomputable section
open MeasureTheory
namespace GlobalLightfieldTheory

def fourierDivergenceSymbol (k : Fin 3 → ℝ) (a : EnergyVector3) : ℂ :=
  ∑ j, (k j : ℂ) * a j

theorem fourierDivergence_curl_zero (k : Fin 3 → ℝ) (a : EnergyVector3) :
    fourierDivergenceSymbol k (fourierCurl k a) = 0 := by
  simp [fourierDivergenceSymbol, fourierCurl, Fin.sum_univ_succ]
  ring

theorem fourierDivergence_sub (k : Fin 3 → ℝ) (a b : EnergyVector3) :
    fourierDivergenceSymbol k (a - b) = fourierDivergenceSymbol k a - fourierDivergenceSymbol k b := by
  simp [fourierDivergenceSymbol, Fin.sum_univ_succ]
  ring

theorem fourierDivergence_smul (k : Fin 3 → ℝ) (c : ℂ) (a : EnergyVector3) :
    fourierDivergenceSymbol k (c • a) = c * fourierDivergenceSymbol k a := by
  simp [fourierDivergenceSymbol, Fin.sum_univ_succ]
  ring

/-- Modewise Gauss constraints with charge fixed by source continuity.
This does not assert that a distributional charge is an L² function. -/
def FourierGaussLaw {I : Type*} [MeasurableSpace I] (ν : Measure I) (k : I → Fin 3 → ℝ)
    (ω : ℝ) (ε μ : ℂ) (J E H : MaxwellEnergyField I ν) : Prop :=
  ∀ᵐ n ∂ν,
    (Complex.I * (ω : ℂ)) * (ε * fourierDivergenceSymbol (k n) (E n)) = fourierDivergenceSymbol (k n) (J n) ∧
      μ * fourierDivergenceSymbol (k n) (H n) = 0

/-- Both Gauss constraints are consequences of the two curl equations and the actual curl graph. -/
theorem fourier_maxwell_gauss {I : Type*} [MeasurableSpace I] {ν : Measure I}
    (k : I → Fin 3 → ℝ) (ω : ℝ) (hω : 0 < ω) (ε μ : ℂ)
    (J E H curlE curlH : MaxwellEnergyField I ν)
    (hE : FourierCurlGraph ν k E curlE) (hH : FourierCurlGraph ν k H curlH)
    (hCE : curlE = (Complex.I * (ω : ℂ) * μ) • H)
    (hCH : curlH = J - (Complex.I * (ω : ℂ) * ε) • E) :
    FourierGaussLaw ν k ω ε μ J E H := by
  have hCEae : ∀ᵐ n ∂ν, curlE n = (Complex.I * (ω : ℂ) * μ) • H n := by
    rw [hCE]
    exact Lp.coeFn_smul _ _
  have hCHae : ∀ᵐ n ∂ν, curlH n = J n - (Complex.I * (ω : ℂ) * ε) • E n := by
    rw [hCH]
    filter_upwards [Lp.coeFn_sub J ((Complex.I * (ω : ℂ) * ε) • E),
      Lp.coeFn_smul (Complex.I * (ω : ℂ) * ε) E] with n hn hs
    rw [hn]
    change J n - ((Complex.I * (ω : ℂ) * ε) • E) n = _
    rw [hs]
    rfl
  have hfreq : Complex.I * (ω : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hω.ne')
  filter_upwards [hE, hH, hCEae, hCHae] with n hEn hHn hCEn hCHn
  have hde := congrArg (fourierDivergenceSymbol (k n)) hEn
  have hdh := congrArg (fourierDivergenceSymbol (k n)) hHn
  rw [fourierDivergence_curl_zero, hCEn, fourierDivergence_smul] at hde
  rw [fourierDivergence_curl_zero, hCHn, fourierDivergence_sub, fourierDivergence_smul] at hdh
  constructor
  · simpa only [mul_assoc] using (sub_eq_zero.mp hdh).symm
  · have hprod : (Complex.I * (ω : ℂ)) * (μ * fourierDivergenceSymbol (k n) (H n)) = 0 := by
      simpa only [mul_assoc] using hde
    exact (mul_eq_zero.mp hprod).resolve_left hfreq
end GlobalLightfieldTheory
