module
public import GlobalLightfieldTheory.Identifiability.MaxwellConstitutive
@[expose] public section

namespace GlobalLightfieldTheory.Tests
open GlobalLightfieldTheory

example (ω : ℝ) (hω : 0 < ω) (k : Fin 3 → ℝ)
    (sourceE sourceH E H : EnergyVector3) (ε₀ ε₁ μ₀ μ₁ : ℂ)
    (hE : E ≠ 0) (hH : H ≠ 0)
    (hE₀ : maxwellEnergyResidualE ω (scalarConstitutive ε₀) E (fourierCurl k H) = sourceE)
    (hE₁ : maxwellEnergyResidualE ω (scalarConstitutive ε₁) E (fourierCurl k H) = sourceE)
    (hH₀ : maxwellEnergyResidualH ω (scalarConstitutive μ₀) H (fourierCurl k E) = sourceH)
    (hH₁ : maxwellEnergyResidualH ω (scalarConstitutive μ₁) H (fourierCurl k E) = sourceH) :
    ε₀ = ε₁ ∧ μ₀ = μ₁ :=
  fourier_maxwell_scalar_source_identifiability ω hω k sourceE sourceH E H
    ε₀ ε₁ μ₀ μ₁ hE hH hE₀ hE₁ hH₀ hH₁

example (ω : ℝ) (hω : 0 < ω) (k : Fin 3 → ℝ) (ε₀ ε₁ : ℂ)
    (E₀ E₁ H₀ H₁ sourceE : EnergyVector3)
    (h₀ : maxwellEnergyResidualE ω (scalarConstitutive ε₀) E₀ (fourierCurl k H₀) = sourceE)
    (h₁ : maxwellEnergyResidualE ω (scalarConstitutive ε₁) E₁ (fourierCurl k H₁) = sourceE) :
    ω * ‖E₀‖ * ‖ε₁ - ε₀‖ ≤
      ‖fourierCurl k H₁ - fourierCurl k H₀‖ + ω * ‖ε₁‖ * ‖E₁ - E₀‖ :=
  fourier_maxwell_scalar_e_coefficient_bound ω hω k ε₀ ε₁ E₀ E₁ H₀ H₁ sourceE h₀ h₁

example (ω : ℝ) (hω : 0 < ω) (k : Fin 3 → ℝ) (μ₀ μ₁ : ℂ)
    (H₀ H₁ E₀ E₁ sourceH : EnergyVector3)
    (h₀ : maxwellEnergyResidualH ω (scalarConstitutive μ₀) H₀ (fourierCurl k E₀) = sourceH)
    (h₁ : maxwellEnergyResidualH ω (scalarConstitutive μ₁) H₁ (fourierCurl k E₁) = sourceH) :
    ω * ‖H₀‖ * ‖μ₁ - μ₀‖ ≤
      ‖fourierCurl k E₁ - fourierCurl k E₀‖ + ω * ‖μ₁‖ * ‖H₁ - H₀‖ :=
  fourier_maxwell_scalar_h_coefficient_bound ω hω k μ₀ μ₁ H₀ H₁ E₀ E₁ sourceH h₀ h₁

example (ω : ℝ) (hω : 0 < ω) (k : Fin 3 → ℝ)
    (sourceE sourceH : EnergyVector3) (A : Set (ℂ × ℂ))
    (fieldMap : {p : ℂ × ℂ // p ∈ A} → EnergyVector3 × EnergyVector3)
    (hadmissible : ∀ p,
      ScalarMaxwellAdmissible ω (fourierCurl k) sourceE sourceH p.val (fieldMap p)) :
    FiberConstant fieldMap (fun p => p.val) :=
  scalarMaxwell_fullField_fiberConstant ω hω (fourierCurl k) sourceE sourceH A fieldMap hadmissible

#print axioms maxwell_scalar_source_identifiability
#print axioms fourier_maxwell_scalar_source_identifiability
#print axioms maxwell_scalar_e_coefficient_bound
#print axioms fourier_maxwell_scalar_e_coefficient_bound
#print axioms fourier_maxwell_scalar_h_coefficient_bound
#print axioms maxwell_scalar_h_coefficient_bound
#print axioms scalarMaxwell_fullField_fiberConstant

end GlobalLightfieldTheory.Tests
