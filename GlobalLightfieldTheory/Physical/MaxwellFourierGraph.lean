module
public import GlobalLightfieldTheory.Physical.MaxwellFourier
public import GlobalLightfieldTheory.Physical.MaxwellWeightedEnergy
public import Mathlib.MeasureTheory.Measure.Count
@[expose] public section
noncomputable section
open MeasureTheory
namespace GlobalLightfieldTheory

/-- The unbounded Fourier curl graph: both field and curl belong to L²;
no bounded curl on the whole L² space or finite spectral cutoff is postulated. -/
def FourierCurlGraph {I : Type*} [MeasurableSpace I] (ν : Measure I)
    (k : I → Fin 3 → ℝ) (u curlu : MaxwellEnergyField I ν) : Prop :=
  ∀ᵐ n ∂ν, curlu n = fourierCurl (k n) (u n)

theorem fourier_graph_sub {I : Type*} [MeasurableSpace I] {ν : Measure I}
    (k : I → Fin 3 → ℝ) (u₁ curlu₁ u₀ curlu₀ : MaxwellEnergyField I ν)
    (h₁ : FourierCurlGraph ν k u₁ curlu₁) (h₀ : FourierCurlGraph ν k u₀ curlu₀) :
    FourierCurlGraph ν k (u₁ - u₀) (curlu₁ - curlu₀) := by
  filter_upwards [h₁, h₀, Lp.coeFn_sub u₁ u₀, Lp.coeFn_sub curlu₁ curlu₀]
    with n h₁n h₀n hun hcn
  rw [hcn, hun]
  change curlu₁ n - curlu₀ n = fourierCurl (k n) (u₁ n - u₀ n)
  rw [h₁n, h₀n]
  exact (fourierCurl_sub (k n) (u₁ n) (u₀ n)).symm

/-- The actual Fourier symbol self-adjointness lifts to the full L² graph. -/
theorem fourier_graph_green_inner {I : Type*} [MeasurableSpace I] {ν : Measure I}
    (k : I → Fin 3 → ℝ) (E H curlE curlH : MaxwellEnergyField I ν)
    (hE : FourierCurlGraph ν k E curlE) (hH : FourierCurlGraph ν k H curlH) :
    inner ℂ E curlH = inner ℂ curlE H := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hE, hH] with n hEn hHn
  rw [hHn, hEn]
  exact fourierCurl_inner_selfAdjoint (k n) (E n) (H n)

theorem fourier_graph_green_defect {I : Type*} [MeasurableSpace I] {ν : Measure I}
    (k : I → Fin 3 → ℝ) (E H curlE curlH : MaxwellEnergyField I ν)
    (hE : FourierCurlGraph ν k E curlE) (hH : FourierCurlGraph ν k H curlH) :
    maxwellGreenDefect E H curlE curlH = 0 := by
  have hg := fourier_graph_green_inner k E H curlE curlH hE hH
  have hs : (inner ℂ curlE H).re = (inner ℂ H curlE).re := by
    convert! inner_re_symm (𝕜 := ℂ) curlE H using 1
  unfold maxwellGreenDefect
  rw [hg, hs, sub_self]

abbrev MaxwellFourierIndex := Fin 3 → ℤ
abbrev MaxwellLatticeField := MaxwellEnergyField MaxwellFourierIndex Measure.count

def maxwellLatticeWaveVector (n : MaxwellFourierIndex) : Fin 3 → ℝ := fun j => (n j : ℝ)

/-- A concrete untruncated lattice model with homogeneous lossy constitutive coefficients.
The Green cancellation is proved from the curl graph, not supplied as an extra assumption. -/
theorem maxwell_lattice_weighted_energy (ω a b : ℝ) (hω : 0 < ω) (ha : 0 < a) (hb : 0 < b)
    (ε μ : ℂ) (hε : a ≤ ε.im) (hμ : b ≤ μ.im)
    (E H curlE curlH : MaxwellLatticeField)
    (hE : FourierCurlGraph Measure.count maxwellLatticeWaveVector E curlE)
    (hH : FourierCurlGraph Measure.count maxwellLatticeWaveVector H curlH) :
    maxwellWeightedNorm a b E H ≤
      maxwellDualResidualNorm a b
        (maxwellEnergyResidualE ω (scalarConstitutive ε) E curlH)
        (maxwellEnergyResidualH ω (scalarConstitutive μ) H curlE) / ω := by
  exact maxwell_weighted_loss_bound ω a b hω ha hb
    (scalarConstitutive ε) (scalarConstitutive μ)
    (scalarConstitutive_loss ε a hε) (scalarConstitutive_loss μ b hμ)
    E H curlE curlH (fourier_graph_green_defect maxwellLatticeWaveVector E H curlE curlH hE hH)
end GlobalLightfieldTheory
