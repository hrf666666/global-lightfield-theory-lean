module
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.InnerProductSpace.PiL2
@[expose] public section
noncomputable section
open MeasureTheory
namespace GlobalLightfieldTheory
abbrev Position3 := EuclideanSpace ℝ (Fin 3)
/-- Actual unit directions; angular measure is supplied explicitly. -/
abbrev UnitDirection := {w : Position3 // ‖w‖ = 1}
instance unitDirectionMeasurableSpace : MeasurableSpace UnitDirection := borel _
abbrev StokesVector := Fin 4 → ℝ
/-- Cone of physically admissible Stokes vectors. -/
def StokesAdmissible (s : StokesVector) : Prop :=
  0 ≤ s 0 ∧ s 1 ^ 2 + s 2 ^ 2 + s 3 ^ 2 ≤ s 0 ^ 2
/-- Square-integrable Stokes radiance on a measured position-direction product. -/
abbrev LightField (Position Direction : Type*) [MeasurableSpace Position]
    [MeasurableSpace Direction] (μPosition : Measure Position) (μDirection : Measure Direction) :=
  Lp StokesVector 2 (μPosition.prod μDirection)
abbrev FullLightField (Position : Type*) [MeasurableSpace Position]
    (μPosition : Measure Position) (σ : Measure UnitDirection) :=
  LightField Position UnitDirection μPosition σ
def AdmissibleLightField {Position Direction : Type*} [MeasurableSpace Position]
    [MeasurableSpace Direction] (μPosition : Measure Position) (μDirection : Measure Direction)
    (L : LightField Position Direction μPosition μDirection) : Prop :=
  ∀ᵐ q ∂(μPosition.prod μDirection), StokesAdmissible (L q)
end GlobalLightfieldTheory
