module
public import GlobalLightfieldTheory.Physical.MaxwellFourier

@[expose] public section
namespace GlobalLightfieldTheory

example (a : EnergyVector3) :
    fourierCurl (fun _ : Fin 3 => (0 : ℝ)) a = 0 := by
  exact fourierCurl_zero a

example (k : Fin 3 → ℝ) (a : EnergyVector3) :
    inner ℂ a (fourierCurl k a) = inner ℂ (fourierCurl k a) a := by
  exact fourierCurl_inner_selfAdjoint k a a

example (k : Fin 3 → ℝ) (a : EnergyVector3) :
    Complex.re (inner ℂ a (fourierCurl k a)) =
      Complex.re (inner ℂ a (fourierCurl k a)) := by
  exact fourierCurl_inner_re_swap k a a

example (k : Fin 3 → ℝ) (a b : EnergyVector3) :
    fourierCurl k (a + b) = fourierCurl k a + fourierCurl k b :=
  fourierCurl_add k a b

example (k : Fin 3 → ℝ) (c : ℂ) (a : EnergyVector3) :
    fourierCurl k (c • a) = c • fourierCurl k a :=
  fourierCurl_smul k c a

example (k : Fin 3 → ℝ) (a b : EnergyVector3) :
    fourierCurl k (a - b) = fourierCurl k a - fourierCurl k b :=
  fourierCurl_sub k a b

def resonanceK : Fin 3 → ℝ := ![0, 0, 1]

def resonanceA : EnergyVector3 := !₂[(1 : ℂ), 0, 0]

def resonanceB : EnergyVector3 := !₂[0, (1 : ℂ), 0]

theorem fourierCurl_resonance_a :
    fourierCurl resonanceK resonanceA = Complex.I • resonanceB := by
  ext i
  fin_cases i <;> norm_num [fourierCurl, resonanceK, resonanceA, resonanceB]

theorem fourierCurl_resonance_b :
    fourierCurl resonanceK resonanceB = -Complex.I • resonanceA := by
  ext i
  fin_cases i <;> norm_num [fourierCurl, resonanceK, resonanceA, resonanceB]

theorem resonanceA_ne_zero : resonanceA ≠ 0 := by
  intro h
  have h0 := congrArg (fun x : EnergyVector3 => x 0) h
  norm_num [resonanceA] at h0

/-- This resonant pair has zero cross real pairings despite its nonzero first vector. -/
theorem resonance_cross_real_pairing_zero :
    Complex.re (inner ℂ resonanceA (fourierCurl resonanceK resonanceB)) = 0 ∧
    Complex.re (inner ℂ resonanceB (fourierCurl resonanceK resonanceA)) = 0 := by
  constructor
  · rw [fourierCurl_resonance_b]
    norm_num [PiLp.inner_apply, Fin.sum_univ_succ, resonanceA, resonanceB]
  · rw [fourierCurl_resonance_a]
    norm_num [PiLp.inner_apply, Fin.sum_univ_succ, resonanceA, resonanceB]

end GlobalLightfieldTheory
