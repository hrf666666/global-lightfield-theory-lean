module
public import GlobalLightfieldTheory.Analysis.PhaseMaxwellBridge
@[expose] public section
noncomputable section
open MeasureTheory
namespace GlobalLightfieldTheory

/-- A constant phase acts exactly as scalar multiplication on the L² quotient. -/
theorem boundedPhaseL2_const_eq {P : Type*} [MeasurableSpace P] {ν : Measure P}
    (c : ℂ) (hc : ‖c‖ ≤ 1) (u : MaxwellEnergyField P ν) :
    boundedPhaseL2 (fun _ : P => c) aestronglyMeasurable_const
      (Filter.Eventually.of_forall (fun _ => hc)) u = c • u := by
  apply Lp.ext
  filter_upwards [boundedPhaseL2_apply_ae (fun _ : P => c) aestronglyMeasurable_const
    (Filter.Eventually.of_forall (fun _ => hc)) u, Lp.coeFn_smul c u] with x hp hs
  rw [hp, hs]
  rfl

example {P : Type*} [MeasurableSpace P] {ν : Measure P} (u : MaxwellEnergyField P ν) :
    boundedPhaseL2 (fun _ : P => (1 : ℂ)) aestronglyMeasurable_const (by simp) u = u := by
  simpa using boundedPhaseL2_const_eq (ν := ν) 1 (by norm_num) u

example {P : Type*} [MeasurableSpace P] {ν : Measure P} (u : MaxwellEnergyField P ν) :
    boundedPhaseL2 (fun _ : P => (0 : ℂ)) aestronglyMeasurable_const (by simp) u = 0 := by
  simpa using boundedPhaseL2_const_eq (ν := ν) 0 (by norm_num) u

#check maxwell_phase_residual_error
#check maxwell_phase_receiver_error

end GlobalLightfieldTheory
