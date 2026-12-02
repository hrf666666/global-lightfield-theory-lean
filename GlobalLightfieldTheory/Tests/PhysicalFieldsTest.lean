module
public import GlobalLightfieldTheory.Physical.Spaces
public import GlobalLightfieldTheory.Physical.Polarization
public import GlobalLightfieldTheory.Physical.Maxwell
public import GlobalLightfieldTheory.Physical.BSDF
public import GlobalLightfieldTheory.Physical.Receiver

@[expose] public section
open MeasureTheory
namespace GlobalLightfieldTheory.Tests.PhysicalFields

open GlobalLightfieldTheory

example (j : JonesCartesian) : StokesAdmissible (jonesToStokes j) :=
  jonesToStokes_admissible j

example (Position Direction : Type*) [MeasurableSpace Position] [MeasurableSpace Direction]
    (μPosition : Measure Position) (μDirection : Measure Direction) : Type _ :=
  LightField Position Direction μPosition μDirection

example (Position : Type*) [MeasurableSpace Position] (μ : Measure Position) : Type _ :=
  MaxwellProblem Position μ

example (F D T : Type*) [NormedAddCommGroup F] [NormedAddCommGroup D]
    [NormedAddCommGroup T] [NormedSpace ℝ F] [NormedSpace ℝ D] [NormedSpace ℝ T] : Type _ :=
  Receiver F D T

end GlobalLightfieldTheory.Tests.PhysicalFields
