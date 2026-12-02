module
public import GlobalLightfieldTheory.Physical.MaxwellFourierGraph
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
@[expose] public section
noncomputable section
open MeasureTheory
namespace GlobalLightfieldTheory

/-- A uniformly bounded modewise construction stays in the full countable L² space.
There is no finite-support or spectral-cutoff hypothesis. -/
theorem countable_maxwell_memLp_of_bound {I : Type*} [MeasurableSpace I]
    [Countable I] [MeasurableSingletonClass I] (ν : Measure I)
    (R S : MaxwellEnergyField I ν) (C : ℝ) (f : I → EnergyVector3)
    (hf : ∀ n, ‖f n‖ ≤ C * (‖R n‖ + ‖S n‖)) : MemLp f 2 ν := by
  let : MeasurableSpace EnergyVector3 := borel EnergyVector3
  have : BorelSpace EnergyVector3 := ⟨rfl⟩
  have hg : MemLp (fun n => C * (‖R n‖ + ‖S n‖)) 2 ν :=
    ((Lp.memLp R).norm.add (Lp.memLp S).norm).const_mul C
  exact hg.mono' (measurable_of_countable f).aestronglyMeasurable (Filter.Eventually.of_forall hf)

end GlobalLightfieldTheory
