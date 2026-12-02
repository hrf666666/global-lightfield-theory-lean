module
public import GlobalLightfieldTheory.Physical.Maxwell
public import GlobalLightfieldTheory.Physical.MaxwellWeightedEnergy
public import Mathlib.Tactic.Abel
@[expose] public section
noncomputable section
open MeasureTheory
namespace GlobalLightfieldTheory

/-- The original Maxwell model and the energy estimates use the same Hilbert L² carrier. -/
theorem maxwell_model_energy_space (P : Type*) [MeasurableSpace P] (ν : Measure P) :
    MaxwellField P ν = MaxwellEnergyField P ν := rfl

/-- The established frequency-domain Maxwell equations imply the two energy residual equations. -/
theorem maxwell_model_residuals {P : Type*} [MeasurableSpace P] {ν : Measure P}
    (problem : MaxwellProblem P ν) (u : MaxwellGraphState P ν problem.curlGraph)
    (hsol : problem.IsSolution u) :
    maxwellEnergyResidualE problem.frequency problem.permittivity u.electric u.curlMagnetic = -problem.source ∧
      maxwellEnergyResidualH problem.frequency problem.permeability u.magnetic u.curlElectric = 0 := by
  constructor
  · unfold maxwellEnergyResidualE
    rw [hsol.2.1]
    abel
  · unfold maxwellEnergyResidualH
    rw [hsol.1, sub_self]

/-- Material-loss source bound for an actual solution of the existing Maxwell model.
The boundary/graph Green condition is explicit; existence is not assumed to follow merely from it. -/
theorem maxwell_model_energy_bound {P : Type*} [MeasurableSpace P] {ν : Measure P}
    (problem : MaxwellProblem P ν) (u : MaxwellGraphState P ν problem.curlGraph)
    (hsol : problem.IsSolution u) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hε : LossyConstitutive problem.permittivity a) (hμ : LossyConstitutive problem.permeability b)
    (hGreen : maxwellGreenDefect u.electric u.magnetic u.curlElectric u.curlMagnetic = 0) :
    maxwellWeightedNorm a b u.electric u.magnetic ≤
      maxwellDualResidualNorm a b (-problem.source) 0 / problem.frequency := by
  have h := maxwell_weighted_loss_bound problem.frequency a b problem.frequency_pos ha hb
    problem.permittivity problem.permeability hε hμ u.electric u.magnetic
    u.curlElectric u.curlMagnetic hGreen
  rw [(maxwell_model_residuals problem u hsol).1, (maxwell_model_residuals problem u hsol).2] at h
  exact h
end GlobalLightfieldTheory
