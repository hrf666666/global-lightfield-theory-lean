module
public import GlobalLightfieldTheory.Physical.MaxwellEnergy
@[expose] public section
open GlobalLightfieldTheory
example (α : ℝ)
    (ε μ : ℂ) (hε : α ≤ ε.im) (hμ : α ≤ μ.im) :
    LossyConstitutive (scalarConstitutive ε : ℂ →L[ℂ] ℂ) α ∧
      LossyConstitutive (scalarConstitutive μ : ℂ →L[ℂ] ℂ) α :=
  ⟨scalarConstitutive_loss ε α hε, scalarConstitutive_loss μ α hμ⟩
example : maxwellPairNorm (1 : ℂ) 0 = 1 := by
  norm_num [maxwellPairNorm]
#check maxwell_material_energy_identity
#check maxwell_loss_energy_bound
