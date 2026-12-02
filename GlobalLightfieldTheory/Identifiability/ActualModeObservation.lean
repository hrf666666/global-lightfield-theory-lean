module
public import GlobalLightfieldTheory.Physical.MaxwellModeSolver
public import GlobalLightfieldTheory.Identifiability.MaxwellConstitutive
public import GlobalLightfieldTheory.Identifiability.Nonlinear
public import Mathlib.Analysis.Normed.Module.FiniteDimension
@[expose] public section
noncomputable section
namespace GlobalLightfieldTheory

/-- Homogeneous isotropic material parameters with a fixed positive-loss lower bound. -/
abbrev LossyModeMaterial (α : ℝ) := {p : ℂ × ℂ // α ≤ p.1.im ∧ α ≤ p.2.im}

/-- The nonlinear forward map is the constructed Maxwell inverse, not an unspecified
observation function. Data here are the full complex E,H of one prescribed mode. -/
def lossyModeObservation (ω α : ℝ) (hω : 0 < ω) (hα : 0 < α)
    (k : Fin 3 → ℝ) (source : ModeState) (p : LossyModeMaterial α) : ModeState :=
  fourierModeSolver ω α hω hα p.val.1 p.val.2 p.property.1 p.property.2 k source

theorem lossyModeObservation_residualE (ω α : ℝ) (hω : 0 < ω) (hα : 0 < α)
    (k : Fin 3 → ℝ) (source : ModeState) (p : LossyModeMaterial α) :
    maxwellEnergyResidualE ω (scalarConstitutive p.val.1)
      (lossyModeObservation ω α hω hα k source p).1
      (fourierCurl k (lossyModeObservation ω α hω hα k source p).2) = source.1 := by
  have hs := congrArg Prod.fst
    (fourierModeSolver_solves ω α hω hα p.val.1 p.val.2 p.property.1 p.property.2 k source)
  exact hs

theorem lossyModeObservation_residualH (ω α : ℝ) (hω : 0 < ω) (hα : 0 < α)
    (k : Fin 3 → ℝ) (source : ModeState) (p : LossyModeMaterial α) :
    maxwellEnergyResidualH ω (scalarConstitutive p.val.2)
      (lossyModeObservation ω α hω hα k source p).2
      (fourierCurl k (lossyModeObservation ω α hω hα k source p).1) = source.2 := by
  have hs := congrArg Prod.snd
    (fourierModeSolver_solves ω α hω hα p.val.1 p.val.2 p.property.1 p.property.2 k source)
  exact hs

/-- Excitation is a real restriction: both observed complex fields must be nonzero.
No claim is made that every source or mode satisfies it. -/
abbrev ExcitedModeMaterial (ω α : ℝ) (hω : 0 < ω) (hα : 0 < α)
    (k : Fin 3 → ℝ) (source : ModeState) :=
  {p : LossyModeMaterial α //
    (lossyModeObservation ω α hω hα k source p).1 ≠ 0 ∧
    (lossyModeObservation ω α hω hα k source p).2 ≠ 0}

def excitedModeObservation (ω α : ℝ) (hω : 0 < ω) (hα : 0 < α)
    (k : Fin 3 → ℝ) (source : ModeState)
    (p : ExcitedModeMaterial ω α hω hα k source) : ModeState :=
  lossyModeObservation ω α hω hα k source p.val

/-- Global coefficient identifiability for the actual nonlinear forward map, on its
explicitly excited homogeneous-material class. -/
theorem excitedMode_fiberConstant (ω α : ℝ) (hω : 0 < ω) (hα : 0 < α)
    (k : Fin 3 → ℝ) (source : ModeState) :
    FiberConstant (excitedModeObservation ω α hω hα k source) (fun p => p.val.val) := by
  intro p q hpq
  have he := congrArg Prod.fst hpq
  have hh := congrArg Prod.snd hpq
  change (lossyModeObservation ω α hω hα k source p.val).1 =
    (lossyModeObservation ω α hω hα k source q.val).1 at he
  change (lossyModeObservation ω α hω hα k source p.val).2 =
    (lossyModeObservation ω α hω hα k source q.val).2 at hh
  have hqE := lossyModeObservation_residualE ω α hω hα k source q.val
  have hqH := lossyModeObservation_residualH ω α hω hα k source q.val
  rw [← he, ← hh] at hqE hqH
  have hi := fourier_maxwell_scalar_source_identifiability ω hω k source.1 source.2
    (lossyModeObservation ω α hω hα k source p.val).1
    (lossyModeObservation ω α hω hα k source p.val).2
    p.val.val.1 q.val.val.1 p.val.val.2 q.val.val.2 p.property.1 p.property.2
    (lossyModeObservation_residualE ω α hω hα k source p.val) hqE
    (lossyModeObservation_residualH ω α hω hα k source p.val) hqH
  exact Prod.ext hi.1 hi.2

theorem excitedModeObservation_injective (ω α : ℝ) (hω : 0 < ω) (hα : 0 < α)
    (k : Fin 3 → ℝ) (source : ModeState) :
    Function.Injective (excitedModeObservation ω α hω hα k source) := by
  intro p q hpq
  apply Subtype.ext
  apply Subtype.ext
  exact excitedMode_fiberConstant ω α hω hα k source p q hpq

/-- A coefficient decoder exists for all data on the observed range. Its extension
outside that range is arbitrary; no finite-aperture or intensity inverse is implied. -/
theorem excitedMode_has_decoder (ω α : ℝ) (hω : 0 < ω) (hα : 0 < α)
    (k : Fin 3 → ℝ) (source : ModeState) :
    ∃ D : ModeState → ℂ × ℂ, ∀ p : ExcitedModeMaterial ω α hω hα k source,
      D (excitedModeObservation ω α hω hα k source p) = p.val.val :=
  (fiberConstant_iff_decoder _ _).mp (excitedMode_fiberConstant ω α hω hα k source)

/-- Continuity is constructed only for a single finite mode. It does not declare
curl bounded on the complete infinite-dimensional L² space. -/
def fourierCurlContinuous (k : Fin 3 → ℝ) : EnergyVector3 →L[ℂ] EnergyVector3 :=
  ({ toFun := fourierCurl k
     map_add' := fourierCurl_add k
     map_smul' := fourierCurl_smul k } : EnergyVector3 →ₗ[ℂ] EnergyVector3).toContinuousLinearMap

@[simp] theorem fourierCurlContinuous_apply (k : Fin 3 → ℝ) (u : EnergyVector3) :
    fourierCurlContinuous k u = fourierCurl k u := rfl

theorem fourierCurl_difference_bound (k : Fin 3 → ℝ) (u v : EnergyVector3) :
    ‖fourierCurl k u - fourierCurl k v‖ ≤ ‖fourierCurlContinuous k‖ * ‖u - v‖ := by
  simpa only [map_sub, fourierCurlContinuous_apply] using (fourierCurlContinuous k).le_opNorm (u - v)

end GlobalLightfieldTheory
