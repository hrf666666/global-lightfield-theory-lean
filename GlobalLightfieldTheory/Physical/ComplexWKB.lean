module

public import GlobalLightfieldTheory.Physical.Maxwell
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace GlobalLightfieldTheory

/-- The axial complex phase slope for the e^(-iωt) convention. -/
def complexWKBPhaseSlope (ω : ℝ) (n : ℂ) : ℂ :=
  Complex.I * (ω : ℂ) * n

/-- The real-linear exponent iωn x₂ used by the lossy axial WKB ansatz. -/
def complexWKBPhaseArgument (ω : ℝ) (n : ℂ) : CartesianPoint →L[ℝ] ℂ :=
  complexWKBPhaseSlope ω n •
    (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (2 : Fin 3)))

/-- The complex geometric-optics phase exp(iωn x₂). -/
def complexWKBPhasor (ω : ℝ) (n : ℂ) (x : CartesianPoint) : ℂ :=
  Complex.exp (complexWKBPhaseArgument ω n x)

theorem complexWKBPhasor_hasFDerivAt (ω : ℝ) (n : ℂ) (x : CartesianPoint) :
    HasFDerivAt (complexWKBPhasor ω n)
      (complexWKBPhasor ω n x • complexWKBPhaseArgument ω n) x :=
  (complexWKBPhaseArgument ω n).hasFDerivAt.cexp

@[simp] theorem complexWKBPhasor_partial_0 (ω : ℝ) (n : ℂ) (x : CartesianPoint) :
    spatialPartial (complexWKBPhasor ω n) 0 x = 0 := by
  rw [spatialPartial, (complexWKBPhasor_hasFDerivAt ω n x).fderiv]
  simp [complexWKBPhaseArgument]

@[simp] theorem complexWKBPhasor_partial_1 (ω : ℝ) (n : ℂ) (x : CartesianPoint) :
    spatialPartial (complexWKBPhasor ω n) 1 x = 0 := by
  rw [spatialPartial, (complexWKBPhasor_hasFDerivAt ω n x).fderiv]
  simp [complexWKBPhaseArgument]

@[simp] theorem complexWKBPhasor_partial_2 (ω : ℝ) (n : ℂ) (x : CartesianPoint) :
    spatialPartial (complexWKBPhasor ω n) 2 x =
      complexWKBPhasor ω n x * complexWKBPhaseSlope ω n := by
  rw [spatialPartial, (complexWKBPhasor_hasFDerivAt ω n x).fderiv]
  simp [complexWKBPhaseArgument]

@[simp] private theorem spatialPartial_const (c : ℂ) (i : Fin 3) (x : CartesianPoint) :
    spatialPartial (fun _ : CartesianPoint => c) i x = 0 := by
  simp [spatialPartial]

/-- Scalar carrier a(x) exp(iωn x₂). -/
def complexWKBCarrier (a : CartesianPoint → ℂ) (ω : ℝ) (n : ℂ)
    (x : CartesianPoint) : ℂ :=
  a x * complexWKBPhasor ω n x

theorem complexWKBCarrier_differentiable (a : CartesianPoint → ℂ)
    (ha : Differentiable ℝ a) (ω : ℝ) (n : ℂ) :
    Differentiable ℝ (complexWKBCarrier a ω n) := by
  exact ha.mul (fun x => (complexWKBPhasor_hasFDerivAt ω n x).differentiableAt)

theorem complexWKBCarrier_partial (a : CartesianPoint → ℂ)
    (ha : Differentiable ℝ a) (ω : ℝ) (n : ℂ) (i : Fin 3) (x : CartesianPoint) :
    spatialPartial (complexWKBCarrier a ω n) i x =
      a x * spatialPartial (complexWKBPhasor ω n) i x +
        complexWKBPhasor ω n x * spatialPartial a i x := by
  change
    fderiv ℝ (fun y => a y * complexWKBPhasor ω n y) x (Pi.single i 1) =
      a x * fderiv ℝ (complexWKBPhasor ω n) x (Pi.single i 1) +
        complexWKBPhasor ω n x * fderiv ℝ a x (Pi.single i 1)
  rw [fderiv_fun_mul (ha x) ((complexWKBPhasor_hasFDerivAt ω n x).differentiableAt)]
  simp

@[simp] theorem complexWKBCarrier_partial_0 (a : CartesianPoint → ℂ)
    (ha : Differentiable ℝ a) (ω : ℝ) (n : ℂ) (x : CartesianPoint) :
    spatialPartial (complexWKBCarrier a ω n) 0 x =
      complexWKBPhasor ω n x * spatialPartial a 0 x := by
  rw [complexWKBCarrier_partial a ha ω n 0 x]
  simp

@[simp] theorem complexWKBCarrier_partial_1 (a : CartesianPoint → ℂ)
    (ha : Differentiable ℝ a) (ω : ℝ) (n : ℂ) (x : CartesianPoint) :
    spatialPartial (complexWKBCarrier a ω n) 1 x =
      complexWKBPhasor ω n x * spatialPartial a 1 x := by
  rw [complexWKBCarrier_partial a ha ω n 1 x]
  simp

@[simp] theorem complexWKBCarrier_partial_2 (a : CartesianPoint → ℂ)
    (ha : Differentiable ℝ a) (ω : ℝ) (n : ℂ) (x : CartesianPoint) :
    spatialPartial (complexWKBCarrier a ω n) 2 x =
      a x * (complexWKBPhasor ω n x * complexWKBPhaseSlope ω n) +
        complexWKBPhasor ω n x * spatialPartial a 2 x := by
  rw [complexWKBCarrier_partial a ha ω n 2 x,
    complexWKBPhasor_partial_2]

/-- beta = n / mu for the scalar homogeneous constitutive law. -/
def complexWKBBeta (n μ : ℂ) : ℂ := n / μ

@[simp] theorem complexWKBBetaCarrier_partial (a : CartesianPoint → ℂ)
    (ha : Differentiable ℝ a) (ω : ℝ) (n μ : ℂ) (i : Fin 3) (x : CartesianPoint) :
    spatialPartial (fun y => complexWKBBeta n μ * complexWKBCarrier a ω n y) i x =
      complexWKBBeta n μ * spatialPartial (complexWKBCarrier a ω n) i x := by
  change
    fderiv ℝ (fun y => complexWKBBeta n μ * complexWKBCarrier a ω n y) x
      (Pi.single i 1) =
      complexWKBBeta n μ * fderiv ℝ (complexWKBCarrier a ω n) x (Pi.single i 1)
  rw [fderiv_fun_mul
    ((differentiable_const (complexWKBBeta n μ)) x)
    (complexWKBCarrier_differentiable a ha ω n x)]
  simp

/-- Electric field E = e₁ a(x) exp(iωn x₂). -/
def complexWKBElectric (a : CartesianPoint → ℂ) (ω : ℝ) (n : ℂ)
    (x : CartesianPoint) : ComplexVector3 :=
  !₂[complexWKBCarrier a ω n x, 0, 0]

/-- Magnetic field H = e₂ beta a(x) exp(iωn x₂), beta = n / mu. -/
def complexWKBMagnetic (a : CartesianPoint → ℂ) (ω : ℝ) (n μ : ℂ)
    (x : CartesianPoint) : ComplexVector3 :=
  !₂[0, complexWKBBeta n μ * complexWKBCarrier a ω n x, 0]

/-- Phase-free electric residual vector, depending only on amplitude derivatives. -/
def complexWKBResidualEDerivative (a : CartesianPoint → ℂ) (n μ : ℂ)
    (x : CartesianPoint) : ComplexVector3 :=
  !₂[complexWKBBeta n μ * spatialPartial a 2 x, 0,
    -(complexWKBBeta n μ * spatialPartial a 0 x)]

/-- Phase-free magnetic residual vector, depending only on amplitude derivatives. -/
def complexWKBResidualHDerivative (a : CartesianPoint → ℂ)
    (x : CartesianPoint) : ComplexVector3 :=
  !₂[0, spatialPartial a 2 x, -spatialPartial a 1 x]

/-- Actual classical electric residual -curl H - iω ε E for e^(-iωt). -/
def complexWKBResidualE (a : CartesianPoint → ℂ) (ω : ℝ) (n ε μ : ℂ)
    (x : CartesianPoint) : ComplexVector3 :=
  -classicalCurl (complexWKBMagnetic a ω n μ) x -
    (Complex.I * (ω : ℂ)) • (ε • complexWKBElectric a ω n x)

/-- Actual classical magnetic residual curl E - iω μ H for e^(-iωt). -/
def complexWKBResidualH (a : CartesianPoint → ℂ) (ω : ℝ) (n μ : ℂ)
    (x : CartesianPoint) : ComplexVector3 :=
  classicalCurl (complexWKBElectric a ω n) x -
    (Complex.I * (ω : ℂ)) • (μ • complexWKBMagnetic a ω n μ x)

private theorem complexWKBBeta_mul_mu (n μ : ℂ) (hμ : μ ≠ 0) :
    complexWKBBeta n μ * μ = n := by
  unfold complexWKBBeta
  field_simp [hμ]

private theorem complexWKBBeta_mul_n (n ε μ : ℂ) (hμ : μ ≠ 0)
    (heikonal : n ^ 2 = ε * μ) :
    complexWKBBeta n μ * n = ε := by
  unfold complexWKBBeta
  field_simp [hμ]
  simpa [pow_two, mul_comm] using heikonal

private theorem complexWKBBeta_mul_slope (ω : ℝ) (n ε μ : ℂ)
    (hμ : μ ≠ 0) (heikonal : n ^ 2 = ε * μ) :
    complexWKBBeta n μ * complexWKBPhaseSlope ω n =
      (Complex.I * (ω : ℂ)) * ε := by
  calc
    complexWKBBeta n μ * complexWKBPhaseSlope ω n =
        (Complex.I * (ω : ℂ)) * (complexWKBBeta n μ * n) := by
          simp [complexWKBPhaseSlope]
          ring
    _ = (Complex.I * (ω : ℂ)) * ε := by
          rw [complexWKBBeta_mul_n n ε μ hμ heikonal]

private theorem complexWKBPhaseLead (a : CartesianPoint → ℂ) (ω : ℝ)
    (n : ℂ) (x : CartesianPoint) :
    a x * (complexWKBPhasor ω n x * complexWKBPhaseSlope ω n) =
      complexWKBPhaseSlope ω n * (a x * complexWKBPhasor ω n x) := by
  ring

private theorem complexWKBElectricLeadingCancellation (a : CartesianPoint → ℂ)
    (ω : ℝ) (n ε μ : ℂ) (hμ : μ ≠ 0)
    (heikonal : n ^ 2 = ε * μ) (x : CartesianPoint) :
    complexWKBBeta n μ *
        (a x * (complexWKBPhasor ω n x * complexWKBPhaseSlope ω n)) =
      (Complex.I * (ω : ℂ)) *
        (ε * (a x * complexWKBPhasor ω n x)) := by
  calc
    complexWKBBeta n μ *
        (a x * (complexWKBPhasor ω n x * complexWKBPhaseSlope ω n)) =
        (complexWKBBeta n μ * complexWKBPhaseSlope ω n) *
          (a x * complexWKBPhasor ω n x) := by ring
    _ = ((Complex.I * (ω : ℂ)) * ε) *
          (a x * complexWKBPhasor ω n x) := by
          rw [complexWKBBeta_mul_slope ω n ε μ hμ heikonal]
    _ = (Complex.I * (ω : ℂ)) *
          (ε * (a x * complexWKBPhasor ω n x)) := by ring

private theorem complexWKBMagneticLeadingCancellation (a : CartesianPoint → ℂ)
    (ω : ℝ) (n μ : ℂ) (hμ : μ ≠ 0) (x : CartesianPoint) :
    (Complex.I * (ω : ℂ)) *
        (μ * (complexWKBBeta n μ *
          (a x * complexWKBPhasor ω n x))) =
      complexWKBPhaseSlope ω n *
        (a x * complexWKBPhasor ω n x) := by
  calc
    (Complex.I * (ω : ℂ)) *
        (μ * (complexWKBBeta n μ *
          (a x * complexWKBPhasor ω n x))) =
      ((Complex.I * (ω : ℂ)) *
        (μ * complexWKBBeta n μ)) *
          (a x * complexWKBPhasor ω n x) := by ring
    _ = ((Complex.I * (ω : ℂ)) * n) *
          (a x * complexWKBPhasor ω n x) := by
          rw [show μ * complexWKBBeta n μ = n by
            calc
              μ * complexWKBBeta n μ = complexWKBBeta n μ * μ := by ring
              _ = n := complexWKBBeta_mul_mu n μ hμ]
    _ = complexWKBPhaseSlope ω n *
          (a x * complexWKBPhasor ω n x) := rfl

/-- Exact electric residual identity derived from the actual classical curl.
Assumptions are a differentiable scalar amplitude, positive frequency, nonzero μ,
and the homogeneous eikonal equation n² = ε μ. -/
theorem complexWKBResidualE_exact (a : CartesianPoint → ℂ)
    (ha : Differentiable ℝ a) (ω : ℝ) (_hω : 0 < ω) (n ε μ : ℂ)
    (hμ : μ ≠ 0) (heikonal : n ^ 2 = ε * μ) (x : CartesianPoint) :
    complexWKBResidualE a ω n ε μ x =
      complexWKBPhasor ω n x • complexWKBResidualEDerivative a n μ x := by
  have hcancel := complexWKBElectricLeadingCancellation a ω n ε μ hμ heikonal x
  ext i
  fin_cases i
  · simp [complexWKBResidualE, complexWKBMagnetic, complexWKBElectric,
      complexWKBResidualEDerivative, classicalCurl,
      complexWKBBetaCarrier_partial a ha ω n μ 2 x,
      complexWKBCarrier_partial_2 a ha ω n x, mul_add, hcancel]
    simp only [complexWKBCarrier]
    ring_nf
  · simp [complexWKBResidualE, complexWKBMagnetic, complexWKBElectric,
      complexWKBResidualEDerivative, classicalCurl]
  · simp [complexWKBResidualE, complexWKBMagnetic, complexWKBElectric,
      complexWKBResidualEDerivative, classicalCurl,
      complexWKBBetaCarrier_partial a ha ω n μ 0 x,
      complexWKBCarrier_partial_0 a ha ω n x]
    ring_nf

/-- Exact magnetic residual identity derived from the actual classical curl.
Assumptions are a differentiable scalar amplitude, positive frequency, nonzero μ,
and the homogeneous eikonal equation n² = ε μ. -/
theorem complexWKBResidualH_exact (a : CartesianPoint → ℂ)
    (ha : Differentiable ℝ a) (ω : ℝ) (_hω : 0 < ω) (n ε μ : ℂ)
    (hμ : μ ≠ 0) (_heikonal : n ^ 2 = ε * μ) (x : CartesianPoint) :
    complexWKBResidualH a ω n μ x =
      complexWKBPhasor ω n x • complexWKBResidualHDerivative a x := by
  have hcancel := complexWKBMagneticLeadingCancellation a ω n μ hμ x
  ext i
  fin_cases i
  · simp [complexWKBResidualH, complexWKBMagnetic, complexWKBElectric,
      complexWKBResidualHDerivative, classicalCurl]
  · simp [complexWKBResidualH, complexWKBMagnetic, complexWKBElectric,
      complexWKBResidualHDerivative, classicalCurl,
      complexWKBCarrier_partial_2 a ha ω n x,
      complexWKBPhaseLead a ω n x]
    simp only [complexWKBCarrier]
    simp [hcancel]
  · simp [complexWKBResidualH, complexWKBMagnetic, complexWKBElectric,
      complexWKBResidualHDerivative, classicalCurl,
      complexWKBCarrier_partial_1 a ha ω n x]

/-- On the attenuating half-space, the complex geometric-optics phase has modulus at most one. -/
theorem complexWKBPhasor_norm_le_one (ω : ℝ) (hω : 0 < ω) (n : ℂ)
    (x : CartesianPoint) (hside : 0 ≤ n.im * x 2) :
    ‖complexWKBPhasor ω n x‖ ≤ 1 := by
  rw [complexWKBPhasor, Complex.norm_exp]
  have hre :
      (complexWKBPhaseArgument ω n x).re = -(ω * (n.im * x 2)) := by
    simp [complexWKBPhaseArgument, complexWKBPhaseSlope,
      Complex.mul_re, Complex.mul_im, mul_assoc]
  rw [hre]
  apply Real.exp_le_one_iff.mpr
  have hprod : 0 ≤ ω * (n.im * x 2) := mul_nonneg hω.le hside
  nlinarith

theorem complexWKBResidualE_norm_bound (a : CartesianPoint → ℂ)
    (ha : Differentiable ℝ a) (ω : ℝ) (hω : 0 < ω) (n ε μ : ℂ)
    (hμ : μ ≠ 0) (heikonal : n ^ 2 = ε * μ) (x : CartesianPoint)
    (hside : 0 ≤ n.im * x 2) :
    ‖complexWKBResidualE a ω n ε μ x‖ ≤
      ‖complexWKBResidualEDerivative a n μ x‖ := by
  rw [complexWKBResidualE_exact a ha ω hω n ε μ hμ heikonal x]
  calc
    ‖complexWKBPhasor ω n x • complexWKBResidualEDerivative a n μ x‖ =
        ‖complexWKBPhasor ω n x‖ * ‖complexWKBResidualEDerivative a n μ x‖ :=
      norm_smul _ _
    _ ≤ 1 * ‖complexWKBResidualEDerivative a n μ x‖ :=
      mul_le_mul_of_nonneg_right
        (complexWKBPhasor_norm_le_one ω hω n x hside) (norm_nonneg _)
    _ = ‖complexWKBResidualEDerivative a n μ x‖ := one_mul _

theorem complexWKBResidualH_norm_bound (a : CartesianPoint → ℂ)
    (ha : Differentiable ℝ a) (ω : ℝ) (hω : 0 < ω) (n ε μ : ℂ)
    (hμ : μ ≠ 0) (heikonal : n ^ 2 = ε * μ) (x : CartesianPoint)
    (hside : 0 ≤ n.im * x 2) :
    ‖complexWKBResidualH a ω n μ x‖ ≤
      ‖complexWKBResidualHDerivative a x‖ := by
  rw [complexWKBResidualH_exact a ha ω hω n ε μ hμ heikonal x]
  calc
    ‖complexWKBPhasor ω n x • complexWKBResidualHDerivative a x‖ =
        ‖complexWKBPhasor ω n x‖ * ‖complexWKBResidualHDerivative a x‖ :=
      norm_smul _ _
    _ ≤ 1 * ‖complexWKBResidualHDerivative a x‖ :=
      mul_le_mul_of_nonneg_right
        (complexWKBPhasor_norm_le_one ω hω n x hside) (norm_nonneg _)
    _ = ‖complexWKBResidualHDerivative a x‖ := one_mul _

/-- Constant nonzero lossy fixture: n = ε = μ = i and amplitude one. -/
def lossyWKBAmplitude : CartesianPoint → ℂ := fun _ => 1

theorem lossyWKB_eikonal : (Complex.I : ℂ) ^ 2 = Complex.I * Complex.I := by
  rw [pow_two]

theorem lossyWKB_loss_coefficients :
    (Complex.I : ℂ).im = 1 ∧ (Complex.I : ℂ).im = 1 := by
  simp

theorem lossyWKB_halfspace_attenuation (x : CartesianPoint) (hside : 0 ≤ x 2) :
    ‖complexWKBPhasor 1 Complex.I x‖ ≤ 1 :=
  complexWKBPhasor_norm_le_one 1 (by norm_num) Complex.I x (by simpa using hside)

theorem lossyWKB_electric_nonzero_at_origin :
    complexWKBElectric lossyWKBAmplitude 1 Complex.I 0 = !₂[(1 : ℂ), 0, 0] := by
  simp [complexWKBElectric, complexWKBCarrier, complexWKBPhasor,
    complexWKBPhaseArgument, complexWKBPhaseSlope, lossyWKBAmplitude]

theorem lossyWKB_magnetic_nonzero_at_origin :
    complexWKBMagnetic lossyWKBAmplitude 1 Complex.I Complex.I 0 =
      !₂[0, (1 : ℂ), 0] := by
  simp [complexWKBMagnetic, complexWKBCarrier, complexWKBPhasor,
    complexWKBPhaseArgument, complexWKBPhaseSlope, complexWKBBeta, lossyWKBAmplitude]

theorem lossyWKB_electric_ne_zero_at_origin :
    complexWKBElectric lossyWKBAmplitude 1 Complex.I 0 ≠ 0 := by
  rw [lossyWKB_electric_nonzero_at_origin]
  simp

theorem lossyWKB_residualE_zero (x : CartesianPoint) :
    complexWKBResidualE lossyWKBAmplitude 1 Complex.I Complex.I Complex.I x = 0 := by
  have h2 : spatialPartial lossyWKBAmplitude 2 x = 0 := by
    change spatialPartial (fun _ : CartesianPoint => (1 : ℂ)) 2 x = 0
    exact spatialPartial_const (1 : ℂ) 2 x
  have h0 : spatialPartial lossyWKBAmplitude 0 x = 0 := by
    change spatialPartial (fun _ : CartesianPoint => (1 : ℂ)) 0 x = 0
    exact spatialPartial_const (1 : ℂ) 0 x
  rw [complexWKBResidualE_exact lossyWKBAmplitude (differentiable_const 1)
    1 (by norm_num) Complex.I Complex.I Complex.I Complex.I_ne_zero lossyWKB_eikonal x]
  simp [complexWKBResidualEDerivative, h2, h0]

theorem lossyWKB_residualH_zero (x : CartesianPoint) :
    complexWKBResidualH lossyWKBAmplitude 1 Complex.I Complex.I x = 0 := by
  have h2 : spatialPartial lossyWKBAmplitude 2 x = 0 := by
    change spatialPartial (fun _ : CartesianPoint => (1 : ℂ)) 2 x = 0
    exact spatialPartial_const (1 : ℂ) 2 x
  have h1 : spatialPartial lossyWKBAmplitude 1 x = 0 := by
    change spatialPartial (fun _ : CartesianPoint => (1 : ℂ)) 1 x = 0
    exact spatialPartial_const (1 : ℂ) 1 x
  rw [complexWKBResidualH_exact lossyWKBAmplitude (differentiable_const 1)
    1 (by norm_num) Complex.I Complex.I Complex.I Complex.I_ne_zero lossyWKB_eikonal x]
  simp [complexWKBResidualHDerivative, h2, h1]

end GlobalLightfieldTheory
