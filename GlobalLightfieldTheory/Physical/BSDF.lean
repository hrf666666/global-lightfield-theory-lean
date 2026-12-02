module
public import GlobalLightfieldTheory.Physical.Spaces
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
@[expose] public section
open MeasureTheory
namespace GlobalLightfieldTheory

/-- Measurable nonnegative reflection and transmission, with explicit cosine measure.
The passivity inequality is required separately; it is not inferred from nonnegativity. -/
structure BSDFKernel (Position Direction : Type*) [MeasurableSpace Position]
    [MeasurableSpace Direction] (cosineMeasure : Measure Direction) where
  reflection : Position → Direction → Direction → ℝ
  transmission : Position → Direction → Direction → ℝ
  reflection_measurable : Measurable (fun q : Position × Direction × Direction =>
    reflection q.1 q.2.1 q.2.2)
  transmission_measurable : Measurable (fun q : Position × Direction × Direction =>
    transmission q.1 q.2.1 q.2.2)
  reflection_nonneg : ∀ x wi wo, 0 ≤ reflection x wi wo
  transmission_nonneg : ∀ x wi wo, 0 ≤ transmission x wi wo
  energy_integrable : ∀ x wi, Integrable (fun wo =>
    reflection x wi wo + transmission x wi wo) cosineMeasure
  passive : ∀ x wi, (∫ wo, reflection x wi wo + transmission x wi wo ∂cosineMeasure) ≤ 1

noncomputable def BSDFKernel.outgoing {Position Direction : Type*}
    [MeasurableSpace Position] [MeasurableSpace Direction] {ν : Measure Direction}
    (b : BSDFKernel Position Direction ν) (x : Position) (incoming : Direction → ℝ)
    (wo : Direction) : ℝ :=
  ∫ wi, (b.reflection x wi wo + b.transmission x wi wo) * incoming wi ∂ν

@[simp] theorem BSDFKernel.outgoing_zero {Position Direction : Type*}
    [MeasurableSpace Position] [MeasurableSpace Direction] {ν : Measure Direction}
    (b : BSDFKernel Position Direction ν) (x : Position) (wo : Direction) :
    b.outgoing x (fun _ => 0) wo = 0 := by simp [BSDFKernel.outgoing]

end GlobalLightfieldTheory
