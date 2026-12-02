module
public import GlobalLightfieldTheory.Identifiability.Nonlinear
public import GlobalLightfieldTheory.Identifiability.Stability
public section
open GlobalLightfieldTheory
example {Θ Y Z : Type*} [Inhabited Z] (F : Θ → Y) (P : Θ → Z) :
    FiberConstant F P ↔ ∃ D : Y → Z, ∀ x, D (F x) = P x :=
  fiberConstant_iff_decoder F P
example : FiberConstant (fun x : ℝ => x ^ 2) (fun x : ℝ => x ^ 4) := by
  intro x y h
  nlinarith [sq_nonneg (x ^ 2 - y ^ 2)]
