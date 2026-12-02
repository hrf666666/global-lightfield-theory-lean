module
public import GlobalLightfieldTheory.Physical.Spaces
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
@[expose] public section
noncomputable section
namespace GlobalLightfieldTheory
/-- Re/Im components of two transverse Jones amplitudes. -/
abbrev JonesCartesian := Fin 4 → ℝ
def jonesToStokes (j : JonesCartesian) : StokesVector :=
  ![j 0 ^ 2 + j 1 ^ 2 + j 2 ^ 2 + j 3 ^ 2,
    j 0 ^ 2 + j 1 ^ 2 - j 2 ^ 2 - j 3 ^ 2,
    2 * (j 0 * j 2 + j 1 * j 3),
    2 * (j 1 * j 2 - j 0 * j 3)]
theorem jonesToStokes_pure (j : JonesCartesian) :
    (jonesToStokes j) 1 ^ 2 + (jonesToStokes j) 2 ^ 2 + (jonesToStokes j) 3 ^ 2 =
      (jonesToStokes j) 0 ^ 2 := by
  simp [jonesToStokes]
  ring
theorem jonesToStokes_admissible (j : JonesCartesian) : StokesAdmissible (jonesToStokes j) := by
  constructor
  · change 0 ≤ j 0 ^ 2 + j 1 ^ 2 + j 2 ^ 2 + j 3 ^ 2
    positivity
  · exact (jonesToStokes_pure j).le
structure MuellerChannel where
  effect : StokesVector →ₗ[ℝ] StokesVector
  preserves : ∀ s, StokesAdmissible s → StokesAdmissible (effect s)
def MuellerChannel.identity : MuellerChannel where
  effect := LinearMap.id
  preserves := fun _ hs => hs
def MuellerChannel.comp (A B : MuellerChannel) : MuellerChannel where
  effect := A.effect.comp B.effect
  preserves := fun s hs => A.preserves _ (B.preserves s hs)
theorem mueller_intensity_nonnegative (A : MuellerChannel) (s : StokesVector)
    (hs : StokesAdmissible s) : 0 ≤ A.effect s 0 := (A.preserves s hs).1
end GlobalLightfieldTheory
