module
public import GlobalLightfieldTheory.Physical.Spaces
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.MeasureTheory.Function.L2Space
@[expose] public section
noncomputable section
namespace GlobalLightfieldTheory

inductive ReceiverLoad | unloaded | loaded

/-- Separate loaded-data and unloaded-target maps; the states must be passed explicitly. -/
structure Receiver (F D T : Type*) [NormedAddCommGroup F] [NormedAddCommGroup D]
    [NormedAddCommGroup T] [NormedSpace ℝ F] [NormedSpace ℝ D] [NormedSpace ℝ T] where
  loadedMeasurement : F →L[ℝ] D
  unloadedTarget : F →L[ℝ] T

theorem receiver_data_error {F D T : Type*} [NormedAddCommGroup F]
    [NormedAddCommGroup D] [NormedAddCommGroup T] [NormedSpace ℝ F]
    [NormedSpace ℝ D] [NormedSpace ℝ T] (M : Receiver F D T) (u v : F) :
    ‖M.loadedMeasurement u - M.loadedMeasurement v‖ ≤ ‖M.loadedMeasurement‖ * ‖u - v‖ := by
  simpa only [map_sub] using M.loadedMeasurement.le_opNorm (u - v)

/-- A coherent intensity pixel is quadratic in amplitude, not a linear radiance channel. -/
structure CoherentPixel (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] where
  amplitude : F →L[ℂ] ℂ

def CoherentPixel.intensity {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (M : CoherentPixel F) (u : F) : ℝ := Complex.normSq (M.amplitude u)

theorem CoherentPixel.intensity_nonneg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (M : CoherentPixel F) (u : F) : 0 ≤ M.intensity u := Complex.normSq_nonneg _

/-- Finite-energy scalar radiance. Riesz receivers model finite aperture/pixel weighting;
point evaluation is not a bounded functional on an arbitrary L² equivalence class. -/
abbrev ScalarRadiance (Q : Type*) [MeasurableSpace Q] (ν : MeasureTheory.Measure Q) :=
  MeasureTheory.Lp ℝ 2 ν

def apertureReceiver {Q : Type*} [MeasurableSpace Q] (ν : MeasureTheory.Measure Q)
    (weight : ScalarRadiance Q ν) : ScalarRadiance Q ν →L[ℝ] ℝ := innerSL ℝ weight

theorem apertureReceiver_apply {Q : Type*} [MeasurableSpace Q] (ν : MeasureTheory.Measure Q)
    (weight L : ScalarRadiance Q ν) :
    apertureReceiver ν weight L = inner ℝ weight L := rfl

/-- The receiver really is a weighted aperture integral, not an abstract symbol. -/
theorem apertureReceiver_integral {Q : Type*} [MeasurableSpace Q] (ν : MeasureTheory.Measure Q)
    (weight L : ScalarRadiance Q ν) :
    apertureReceiver ν weight L = ∫ q, weight q * L q ∂ν := by
  change inner ℝ weight L = _
  rw [MeasureTheory.L2.inner_def]
  congr 1
  funext q
  simp [mul_comm]

theorem apertureReceiver_error {Q : Type*} [MeasurableSpace Q] (ν : MeasureTheory.Measure Q)
    (weight u v : ScalarRadiance Q ν) :
    ‖apertureReceiver ν weight u - apertureReceiver ν weight v‖ ≤
      ‖apertureReceiver ν weight‖ * ‖u - v‖ := by
  simpa only [map_sub] using (apertureReceiver ν weight).le_opNorm (u - v)

end GlobalLightfieldTheory
