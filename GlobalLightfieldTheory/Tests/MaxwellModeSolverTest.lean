module
public import GlobalLightfieldTheory.Physical.MaxwellModeSolver

@[expose] public section
open GlobalLightfieldTheory

private theorem positive_one : 0 < (1 : Real) := zero_lt_one

private theorem lossy_one : (1 : Real) <= Complex.I.im := by
  rw [Complex.I_im]

private def oneAxisMode : Fin 3 -> Real := fun j => if j = 0 then 1 else 0

private theorem oneAxisMode_is_nonzero : oneAxisMode 0 = (1 : Real) := by
  simp [oneAxisMode]

/-- The solver equation is available for the zero Fourier mode. -/
example (source : ModeState) :
    fourierModeOperator 1 Complex.I Complex.I (fun _ => 0)
      (fourierModeSolver 1 1 positive_one positive_one
        Complex.I Complex.I lossy_one lossy_one (fun _ => 0) source) = source := by
  exact fourierModeSolver_solves 1 1 positive_one positive_one
    Complex.I Complex.I lossy_one lossy_one (fun _ => 0) source

/-- The solver equation is available for a concrete nonzero Fourier mode. -/
example (source : ModeState) :
    fourierModeOperator 1 Complex.I Complex.I oneAxisMode
      (fourierModeSolver 1 1 positive_one positive_one
        Complex.I Complex.I lossy_one lossy_one oneAxisMode source) = source := by
  exact fourierModeSolver_solves 1 1 positive_one positive_one
    Complex.I Complex.I lossy_one lossy_one oneAxisMode source
