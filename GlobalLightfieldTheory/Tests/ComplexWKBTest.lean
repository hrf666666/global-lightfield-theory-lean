module
public import GlobalLightfieldTheory.Physical.ComplexWKB

@[expose] public section
namespace GlobalLightfieldTheory

example (a : CartesianPoint → ℂ) (x : CartesianPoint) :
    complexWKBResidualEDerivative a n μ x =
      !₂[complexWKBBeta n μ * spatialPartial a 2 x, 0,
        -(complexWKBBeta n μ * spatialPartial a 0 x)] := rfl

example (a : CartesianPoint → ℂ) (x : CartesianPoint) :
    complexWKBResidualHDerivative a x =
      !₂[0, spatialPartial a 2 x, -spatialPartial a 1 x] := rfl

example (a : CartesianPoint → ℂ) (ha : Differentiable ℝ a)
    (ω : ℝ) (hω : 0 < ω) (n ε μ : ℂ) (hμ : μ ≠ 0)
    (heikonal : n ^ 2 = ε * μ) (x : CartesianPoint) :
    complexWKBResidualE a ω n ε μ x =
      complexWKBPhasor ω n x • complexWKBResidualEDerivative a n μ x :=
  complexWKBResidualE_exact a ha ω hω n ε μ hμ heikonal x

example (a : CartesianPoint → ℂ) (ha : Differentiable ℝ a)
    (ω : ℝ) (hω : 0 < ω) (n ε μ : ℂ) (hμ : μ ≠ 0)
    (heikonal : n ^ 2 = ε * μ) (x : CartesianPoint) :
    complexWKBResidualH a ω n μ x =
      complexWKBPhasor ω n x • complexWKBResidualHDerivative a x :=
  complexWKBResidualH_exact a ha ω hω n ε μ hμ heikonal x

example (ω : ℝ) (hω : 0 < ω) (n : ℂ) (x : CartesianPoint)
    (hside : 0 ≤ n.im * x 2) :
    ‖complexWKBPhasor ω n x‖ ≤ 1 :=
  complexWKBPhasor_norm_le_one ω hω n x hside

example (a : CartesianPoint → ℂ) (ha : Differentiable ℝ a)
    (ω : ℝ) (hω : 0 < ω) (n ε μ : ℂ) (hμ : μ ≠ 0)
    (heikonal : n ^ 2 = ε * μ) (x : CartesianPoint)
    (hside : 0 ≤ n.im * x 2) :
    ‖complexWKBResidualE a ω n ε μ x‖ ≤
      ‖complexWKBResidualEDerivative a n μ x‖ :=
  complexWKBResidualE_norm_bound a ha ω hω n ε μ hμ heikonal x hside

example (a : CartesianPoint → ℂ) (ha : Differentiable ℝ a)
    (ω : ℝ) (hω : 0 < ω) (n ε μ : ℂ) (hμ : μ ≠ 0)
    (heikonal : n ^ 2 = ε * μ) (x : CartesianPoint)
    (hside : 0 ≤ n.im * x 2) :
    ‖complexWKBResidualH a ω n μ x‖ ≤
      ‖complexWKBResidualHDerivative a x‖ :=
  complexWKBResidualH_norm_bound a ha ω hω n ε μ hμ heikonal x hside

example : (Complex.I : ℂ) ^ 2 = Complex.I * Complex.I :=
  lossyWKB_eikonal

example : (Complex.I : ℂ).im = 1 ∧ (Complex.I : ℂ).im = 1 :=
  lossyWKB_loss_coefficients

example (x : CartesianPoint) (hside : 0 ≤ x 2) :
    ‖complexWKBPhasor 1 Complex.I x‖ ≤ 1 :=
  lossyWKB_halfspace_attenuation x hside

example :
    complexWKBElectric lossyWKBAmplitude 1 Complex.I 0 =
      !₂[(1 : ℂ), 0, 0] :=
  lossyWKB_electric_nonzero_at_origin

example :
    complexWKBMagnetic lossyWKBAmplitude 1 Complex.I Complex.I 0 =
      !₂[0, (1 : ℂ), 0] :=
  lossyWKB_magnetic_nonzero_at_origin

example (x : CartesianPoint) :
    complexWKBResidualE lossyWKBAmplitude 1 Complex.I Complex.I Complex.I x = 0 :=
  lossyWKB_residualE_zero x

example (x : CartesianPoint) :
    complexWKBResidualH lossyWKBAmplitude 1 Complex.I Complex.I x = 0 :=
  lossyWKB_residualH_zero x

#print axioms complexWKBResidualE_exact
#print axioms complexWKBResidualH_exact
#print axioms complexWKBPhasor_norm_le_one
#print axioms lossyWKB_electric_nonzero_at_origin
#print axioms lossyWKB_residualE_zero
#print axioms lossyWKB_residualH_zero

end GlobalLightfieldTheory
