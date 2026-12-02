module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Complex.Basic

@[expose] public section

namespace GlobalLightfieldTheory

/-- Complex-valued energy vectors with three Cartesian components. -/
abbrev EnergyVector3 := EuclideanSpace ℂ (Fin 3)

/-- The three-dimensional Fourier symbol i (k cross ·) for a real wave vector. -/
def fourierCurl (k : Fin 3 → ℝ) (a : EnergyVector3) : EnergyVector3 :=
  !₂[
    Complex.I * ((k 1 : ℂ) * a 2 - (k 2 : ℂ) * a 1),
    Complex.I * ((k 2 : ℂ) * a 0 - (k 0 : ℂ) * a 2),
    Complex.I * ((k 0 : ℂ) * a 1 - (k 1 : ℂ) * a 0)
  ]

/-- The zero wave vector has zero Fourier curl. -/
@[simp] theorem fourierCurl_zero (a : EnergyVector3) :
    fourierCurl (fun _ : Fin 3 => (0 : ℝ)) a = 0 := by
  ext i
  fin_cases i <;> simp [fourierCurl]

/-- The Fourier curl symbol is additive in its field argument. -/
theorem fourierCurl_add (k : Fin 3 → ℝ) (a b : EnergyVector3) :
    fourierCurl k (a + b) = fourierCurl k a + fourierCurl k b := by
  ext i
  fin_cases i <;> simp [fourierCurl] <;> ring

/-- The Fourier curl symbol is complex-linear in its field argument. -/
theorem fourierCurl_smul (k : Fin 3 → ℝ) (c : ℂ) (a : EnergyVector3) :
    fourierCurl k (c • a) = c • fourierCurl k a := by
  ext i
  fin_cases i <;> simp [fourierCurl] <;> ring

/-- The Fourier curl symbol commutes with differences of fields. -/
theorem fourierCurl_sub (k : Fin 3 → ℝ) (a b : EnergyVector3) :
    fourierCurl k (a - b) = fourierCurl k a - fourierCurl k b := by
  calc
    fourierCurl k (a - b) = fourierCurl k a + fourierCurl k (-b) := by
      rw [sub_eq_add_neg, fourierCurl_add]
    _ = fourierCurl k a - fourierCurl k b := by
      rw [← neg_one_smul ℂ b, fourierCurl_smul]
      simp [sub_eq_add_neg]

/-- Coordinate expansion of the Euclidean inner product proves that the
Fourier curl symbol is self-adjoint for real wave vectors. -/
theorem fourierCurl_inner_selfAdjoint (k : Fin 3 → ℝ) (a b : EnergyVector3) :
    inner ℂ a (fourierCurl k b) = inner ℂ (fourierCurl k a) b := by
  simp [PiLp.inner_apply, fourierCurl, Fin.sum_univ_succ]
  ring

/-- The real part of the Fourier curl pairing is symmetric in its two fields. -/
theorem fourierCurl_inner_re_swap (k : Fin 3 → ℝ) (a b : EnergyVector3) :
    Complex.re (inner ℂ a (fourierCurl k b)) =
      Complex.re (inner ℂ b (fourierCurl k a)) := by
  calc
    Complex.re (inner ℂ a (fourierCurl k b)) =
        Complex.re (inner ℂ (fourierCurl k a) b) :=
      congrArg Complex.re (fourierCurl_inner_selfAdjoint k a b)
    _ = Complex.re (inner ℂ b (fourierCurl k a)) := by
      convert! (inner_re_symm (𝕜 := ℂ)
        (x := fourierCurl k a) (y := b))

end GlobalLightfieldTheory
