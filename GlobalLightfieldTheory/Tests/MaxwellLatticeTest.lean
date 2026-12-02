module
public import GlobalLightfieldTheory.Physical.LatticeMaxwellProblem
public import GlobalLightfieldTheory.Tests.MaxwellFourierTest
@[expose] public section
noncomputable section
open MeasureTheory
namespace GlobalLightfieldTheory

/-- A concrete positive-loss material has a solution for every L² current,
not merely for a zero or finite-support source. -/
example (J : MaxwellLatticeField) :
    ∃ u : MaxwellGraphState MaxwellFourierIndex Measure.count
        (latticeMaxwellProblem 1 (by norm_num) Complex.I Complex.I J).curlGraph,
      (latticeMaxwellProblem 1 (by norm_num) Complex.I Complex.I J).IsSolution u := by
  exact latticeMaxwellProblem_has_solution 1 1 (by norm_num) (by norm_num)
    Complex.I Complex.I (by norm_num) (by norm_num) J

/-- Without loss, a genuine Maxwell resonance has a nonzero kernel vector. -/
theorem lossless_maxwell_mode_resonance :
    fourierModeOperator 1 1 1 resonanceK (resonanceA, resonanceB) = 0 := by
  apply Prod.ext
  · change maxwellEnergyResidualE 1 (scalarConstitutive 1) resonanceA
      (fourierCurl resonanceK resonanceB) = 0
    simp [maxwellEnergyResidualE, scalarConstitutive, fourierCurl_resonance_b]
  · change maxwellEnergyResidualH 1 (scalarConstitutive 1) resonanceB
      (fourierCurl resonanceK resonanceA) = 0
    simp [maxwellEnergyResidualH, scalarConstitutive, fourierCurl_resonance_a]

/-- An unrestricted lossless inverse bound is false; positive-loss hypotheses
cannot be silently removed from the Maxwell stability theorem. -/
theorem lossless_maxwell_mode_no_uniform_inverse :
    ¬ ∃ C : ℝ, ∀ u : ModeState,
      maxwellPairNorm u.1 u.2 ≤ C *
        maxwellPairNorm (fourierModeOperator 1 1 1 resonanceK u).1
          (fourierModeOperator 1 1 1 resonanceK u).2 := by
  rintro ⟨C, hC⟩
  have hb := hC (resonanceA, resonanceB)
  rw [lossless_maxwell_mode_resonance] at hb
  have hz : maxwellPairNorm resonanceA resonanceB = 0 := by
    apply le_antisymm
    · simpa [maxwellPairNorm] using hb
    · exact maxwellPairNorm_nonneg _ _
  have hs := maxwellPairNorm_sq resonanceA resonanceB
  rw [hz] at hs
  have hp : 0 < ‖resonanceA‖ := norm_pos_iff.mpr resonanceA_ne_zero
  nlinarith [sq_nonneg ‖resonanceB‖]

#check countable_maxwell_exists
#check maxwell_fourier_unique
#check maxwell_lattice_energy_gap
#check latticeMaxwellProblem_has_solution

end GlobalLightfieldTheory
