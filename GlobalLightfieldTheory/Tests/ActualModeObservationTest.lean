module
public import GlobalLightfieldTheory.Identifiability.ActualModeDecoder
public import GlobalLightfieldTheory.Tests.MaxwellFourierTest
@[expose] public section
noncomputable section
namespace GlobalLightfieldTheory

def actualModeTestMaterial : LossyModeMaterial 1 := ⟨(Complex.I, Complex.I), by norm_num⟩
def actualModeTestSource : ModeState := (2 • resonanceA, 0)
def actualModeTestState : ModeState := (resonanceA, -Complex.I • resonanceB)

theorem actualModeTestState_equation :
    fourierModeOperator 1 Complex.I Complex.I resonanceK actualModeTestState = actualModeTestSource := by
  apply Prod.ext
  · ext i
    fin_cases i <;>
      norm_num [fourierModeOperator, maxwellEnergyResidualE, scalarConstitutive,
        fourierCurl, actualModeTestState, actualModeTestSource, resonanceK, resonanceA, resonanceB]
  · ext i
    fin_cases i <;>
      norm_num [fourierModeOperator, maxwellEnergyResidualH, scalarConstitutive,
        fourierCurl, actualModeTestState, actualModeTestSource, resonanceK, resonanceA, resonanceB]

theorem actualModeTestObservation :
    lossyModeObservation 1 1 (by norm_num) (by norm_num) resonanceK actualModeTestSource
      actualModeTestMaterial = actualModeTestState := by
  apply fourierModeOperator_injective 1 1 (by norm_num) (by norm_num)
    Complex.I Complex.I (by norm_num) (by norm_num) resonanceK
  have hs := fourierModeSolver_solves 1 1 (by norm_num) (by norm_num)
    Complex.I Complex.I (by norm_num) (by norm_num) resonanceK actualModeTestSource
  exact hs.trans actualModeTestState_equation.symm

/-- A nonzero electric-only source gives a genuinely nonempty excited material class.
The decoder and stability contracts are not being exhibited only on an empty domain. -/
theorem actualModeExcitedClass_nonempty :
    Nonempty (ExcitedModeMaterial 1 1 (by norm_num) (by norm_num) resonanceK actualModeTestSource) := by
  refine ⟨⟨actualModeTestMaterial, ?_⟩⟩
  rw [actualModeTestObservation]
  constructor
  · exact resonanceA_ne_zero
  · intro hz
    have h1 := congrArg (fun v : EnergyVector3 => v 1) hz
    simp [actualModeTestState, resonanceB] at h1

#check excitedModeObservation_injective
#check excitedMode_has_decoder
#check excitedMode_coefficient_stability
#check excitedMode_stable_decoder_on
#check fullModeMaterialDecoder_on_excited
#check fullModeMaterialDecoder_stable_on

end GlobalLightfieldTheory
