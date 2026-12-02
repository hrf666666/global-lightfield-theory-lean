module
public import GlobalLightfieldTheory.Physical.ComplexWKB
public import GlobalLightfieldTheory.Analysis.PhaseMaxwellBridge
@[expose] public section
noncomputable section
open MeasureTheory
namespace GlobalLightfieldTheory

/-- Smooth representatives with their actual classical curls in spatial L². This
prevents arbitrary algebraic curl outputs from masquerading as physical fields.
The integration measure/domain and a Green boundary certificate remain explicit. -/
structure ClassicalL2CurlFields (ν : Measure CartesianPoint) where
  classicalElectric : ClassicalVectorField
  classicalMagnetic : ClassicalVectorField
  electric_differentiable : Differentiable ℝ classicalElectric
  magnetic_differentiable : Differentiable ℝ classicalMagnetic
  electric : MaxwellEnergyField CartesianPoint ν
  magnetic : MaxwellEnergyField CartesianPoint ν
  curlElectric : MaxwellEnergyField CartesianPoint ν
  curlMagnetic : MaxwellEnergyField CartesianPoint ν
  electric_repr : ∀ᵐ x ∂ν, electric x = classicalElectric x
  magnetic_repr : ∀ᵐ x ∂ν, magnetic x = classicalMagnetic x
  curlElectric_repr : ∀ᵐ x ∂ν, curlElectric x = classicalCurl classicalElectric x
  curlMagnetic_repr : ∀ᵐ x ∂ν, curlMagnetic x = classicalCurl classicalMagnetic x

/-- Construct a genuine spatial curl-domain witness from finite-energy classical
fields/curls, instead of supplying a free abstract graph. -/
def ClassicalL2CurlFields.ofClassical (ν : Measure CartesianPoint)
    (E H : ClassicalVectorField) (hEd : Differentiable ℝ E) (hHd : Differentiable ℝ H)
    (hE : MemLp E 2 ν) (hH : MemLp H 2 ν)
    (hCE : MemLp (classicalCurl E) 2 ν) (hCH : MemLp (classicalCurl H) 2 ν) :
    ClassicalL2CurlFields ν where
  classicalElectric := E
  classicalMagnetic := H
  electric_differentiable := hEd
  magnetic_differentiable := hHd
  electric := hE.toLp E
  magnetic := hH.toLp H
  curlElectric := hCE.toLp (classicalCurl E)
  curlMagnetic := hCH.toLp (classicalCurl H)
  electric_repr := hE.coeFn_toLp
  magnetic_repr := hH.coeFn_toLp
  curlElectric_repr := hCE.coeFn_toLp
  curlMagnetic_repr := hCH.coeFn_toLp

private theorem scalar_energy_residualE_apply_ae {P : Type*} [MeasurableSpace P] {ν : Measure P}
    (ω : ℝ) (ε : ℂ) (E cH : MaxwellEnergyField P ν) :
    ∀ᵐ x ∂ν, maxwellEnergyResidualE ω (scalarConstitutive ε) E cH x =
      -cH x - (Complex.I * (ω : ℂ) * ε) • E x := by
  simp only [maxwellEnergyResidualE, scalarConstitutive, smul_apply,
    ContinuousLinearMap.id_apply, smul_smul]
  filter_upwards [Lp.coeFn_sub (-cH) ((Complex.I * (ω : ℂ) * ε) • E),
    Lp.coeFn_neg cH, Lp.coeFn_smul (Complex.I * (ω : ℂ) * ε) E] with x hsub hn hs
  rw [hsub]
  change (-cH) x - ((Complex.I * (ω : ℂ) * ε) • E) x = _
  rw [hn, hs]
  rfl

private theorem scalar_energy_residualH_apply_ae {P : Type*} [MeasurableSpace P] {ν : Measure P}
    (ω : ℝ) (μ : ℂ) (H cE : MaxwellEnergyField P ν) :
    ∀ᵐ x ∂ν, maxwellEnergyResidualH ω (scalarConstitutive μ) H cE x =
      cE x - (Complex.I * (ω : ℂ) * μ) • H x := by
  simp only [maxwellEnergyResidualH, scalarConstitutive, smul_apply,
    ContinuousLinearMap.id_apply, smul_smul]
  filter_upwards [Lp.coeFn_sub cE ((Complex.I * (ω : ℂ) * μ) • H),
    Lp.coeFn_smul (Complex.I * (ω : ℂ) * μ) H] with x hsub hs
  rw [hsub]
  change cE x - ((Complex.I * (ω : ℂ) * μ) • H) x = _
  rw [hs]
  rfl

theorem complexWKBPhasor_aestronglyMeasurable (ν : Measure CartesianPoint) (ω : ℝ) (n : ℂ) :
    AEStronglyMeasurable (complexWKBPhasor ω n) ν := by
  have hd : Differentiable ℝ (complexWKBPhasor ω n) :=
    fun x => (complexWKBPhasor_hasFDerivAt ω n x).differentiableAt
  exact hd.continuous.aestronglyMeasurable

/-- Maxwell-to-complex-geometric-optics error for a concrete homogeneous ansatz.
The residual is computed from the actual classical curls; only finite-energy amplitude
derivatives, material losses, eikonal/attenuation and boundary compatibility are supplied.
This is not an arbitrary variable-medium/ray/coherence limit theorem. -/
theorem complexWKB_L2_error (ν : Measure CartesianPoint)
    (ω a b : ℝ) (hω : 0 < ω) (ha : 0 < a) (hb : 0 < b)
    (n ε μ : ℂ) (hε : a ≤ ε.im) (hμ : b ≤ μ.im) (heikonal : n ^ 2 = ε * μ)
    (amp : CartesianPoint → ℂ) (hamp : Differentiable ℝ amp)
    (hside : ∀ᵐ x ∂ν, 0 ≤ n.im * x 2)
    (hR : MemLp (complexWKBResidualEDerivative amp n μ) 2 ν)
    (hS : MemLp (complexWKBResidualHDerivative amp) 2 ν)
    (u₀ u₁ : ClassicalL2CurlFields ν)
    (hE₁ : u₁.classicalElectric = complexWKBElectric amp ω n)
    (hH₁ : u₁.classicalMagnetic = complexWKBMagnetic amp ω n μ)
    (hexactE : maxwellEnergyResidualE ω (scalarConstitutive ε) u₀.electric u₀.curlMagnetic = 0)
    (hexactH : maxwellEnergyResidualH ω (scalarConstitutive μ) u₀.magnetic u₀.curlElectric = 0)
    (hGreen : maxwellGreenDefect (u₁.electric - u₀.electric) (u₁.magnetic - u₀.magnetic)
      (u₁.curlElectric - u₀.curlElectric) (u₁.curlMagnetic - u₀.curlMagnetic) = 0) :
    maxwellWeightedNorm a b (u₁.electric - u₀.electric) (u₁.magnetic - u₀.magnetic) ≤
      maxwellDualResidualNorm a b (hR.toLp _) (hS.toLp _) / ω := by
  have hμne : μ ≠ 0 := by
    intro hz
    simp only [hz, Complex.zero_im] at hμ
    linarith
  have hphase : ∀ᵐ x ∂ν, ‖complexWKBPhasor ω n x‖ ≤ 1 := by
    filter_upwards [hside] with x hx
    exact complexWKBPhasor_norm_le_one ω hω n x hx
  apply maxwell_phase_residual_error ω a b hω ha hb
    (scalarConstitutive ε) (scalarConstitutive μ)
    (scalarConstitutive_loss ε a hε) (scalarConstitutive_loss μ b hμ)
    (complexWKBPhasor ω n) (complexWKBPhasor_aestronglyMeasurable ν ω n) hphase
    u₀.electric u₀.magnetic u₀.curlElectric u₀.curlMagnetic
    u₁.electric u₁.magnetic u₁.curlElectric u₁.curlMagnetic 0 0
    (hR.toLp _) (hS.toLp _) hexactE hexactH hGreen
  · simp only [sub_zero]
    filter_upwards [scalar_energy_residualE_apply_ae ω ε u₁.electric u₁.curlMagnetic,
      u₁.electric_repr, u₁.curlMagnetic_repr, hR.coeFn_toLp] with x hr he hc hrd
    rw [hr, he, hc, hE₁, hH₁, hrd]
    simpa only [complexWKBResidualE, smul_smul] using
      complexWKBResidualE_exact amp hamp ω hω n ε μ hμne heikonal x
  · simp only [sub_zero]
    filter_upwards [scalar_energy_residualH_apply_ae ω μ u₁.magnetic u₁.curlElectric,
      u₁.magnetic_repr, u₁.curlElectric_repr, hS.coeFn_toLp] with x hr hh hc hsd
    rw [hr, hh, hc, hE₁, hH₁, hsd]
    simpa only [complexWKBResidualH, smul_smul] using
      complexWKBResidualH_exact amp hamp ω hω n ε μ hμne heikonal x

/-- For omega=1/h, the computed derivative budget gives an O(h) field error.
Uniformity across h requires uniform losses and amplitude-derivative norms. -/
theorem complexWKB_L2_rate (ν : Measure CartesianPoint)
    (h a b : ℝ) (hh : 0 < h) (ha : 0 < a) (hb : 0 < b)
    (n ε μ : ℂ) (hε : a ≤ ε.im) (hμ : b ≤ μ.im) (heikonal : n ^ 2 = ε * μ)
    (amp : CartesianPoint → ℂ) (hamp : Differentiable ℝ amp)
    (hside : ∀ᵐ x ∂ν, 0 ≤ n.im * x 2)
    (hR : MemLp (complexWKBResidualEDerivative amp n μ) 2 ν)
    (hS : MemLp (complexWKBResidualHDerivative amp) 2 ν)
    (u₀ u₁ : ClassicalL2CurlFields ν)
    (hE₁ : u₁.classicalElectric = complexWKBElectric amp (1 / h) n)
    (hH₁ : u₁.classicalMagnetic = complexWKBMagnetic amp (1 / h) n μ)
    (hexactE : maxwellEnergyResidualE (1 / h) (scalarConstitutive ε) u₀.electric u₀.curlMagnetic = 0)
    (hexactH : maxwellEnergyResidualH (1 / h) (scalarConstitutive μ) u₀.magnetic u₀.curlElectric = 0)
    (hGreen : maxwellGreenDefect (u₁.electric - u₀.electric) (u₁.magnetic - u₀.magnetic)
      (u₁.curlElectric - u₀.curlElectric) (u₁.curlMagnetic - u₀.curlMagnetic) = 0) :
    maxwellWeightedNorm a b (u₁.electric - u₀.electric) (u₁.magnetic - u₀.magnetic) ≤
      maxwellDualResidualNorm a b (hR.toLp _) (hS.toLp _) * h := by
  have he := complexWKB_L2_error ν (1 / h) a b (by positivity) ha hb n ε μ hε hμ heikonal
    amp hamp hside hR hS u₀ u₁ hE₁ hH₁ hexactE hexactH hGreen
  simpa only [div_eq_mul_inv, one_mul, inv_inv] using he

end GlobalLightfieldTheory
