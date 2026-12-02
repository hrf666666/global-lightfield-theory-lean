module
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.Basic.Real.Basic
@[expose] public section
namespace GlobalLightfieldTheory

/-- Finite linear data cannot decode the whole state on an infinite-dimensional space.
This makes a necessary scope restriction explicit: target recovery can still be possible
for a finite-dimensional target quotient or a suitably restricted parameter class. -/
theorem finite_data_no_full_decoder {V : Type*} [AddCommGroup V] [Module ℝ V]
    (hV : ¬ Module.Finite ℝ V) (m : ℕ) (F : V →ₗ[ℝ] (Fin m → ℝ)) :
    ¬ ∃ D : (Fin m → ℝ) → V, ∀ v, D (F v) = v := by
  rintro ⟨D, hD⟩
  apply hV
  apply Module.Finite.of_injective F
  intro x y hxy
  rw [← hD x, ← hD y, hxy]
end GlobalLightfieldTheory
