module
public import GlobalLightfieldTheory.Physical.Spaces
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Analysis.Normed.Operator.Completeness
public import Mathlib.Basic.Complex.Basic
@[expose] public section
noncomputable section
open MeasureTheory
namespace GlobalLightfieldTheory

abbrev ComplexVector3 := EuclideanSpace ℂ (Fin 3)
abbrev MaxwellField (Position : Type*) [MeasurableSpace Position] (μ : Measure Position) :=
  Lp ComplexVector3 2 μ

/-- A graph domain need not be a bounded curl operator on all of L². -/
structure MaxwellGraphState (Position : Type*) [MeasurableSpace Position] (μ : Measure Position)
    (curlGraph : Set (MaxwellField Position μ × MaxwellField Position μ)) where
  electric : MaxwellField Position μ
  magnetic : MaxwellField Position μ
  curlElectric : MaxwellField Position μ
  curlMagnetic : MaxwellField Position μ
  electric_in_domain : (electric, curlElectric) ∈ curlGraph
  magnetic_in_domain : (magnetic, curlMagnetic) ∈ curlGraph

/-- Frequency-domain Maxwell equations with e^(-i ω t) convention.
The graph and boundary predicates are explicit domain obligations. -/
structure MaxwellProblem (Position : Type*) [MeasurableSpace Position] (μ : Measure Position) where
  frequency : ℝ
  frequency_pos : 0 < frequency
  permittivity : MaxwellField Position μ →L[ℂ] MaxwellField Position μ
  permeability : MaxwellField Position μ →L[ℂ] MaxwellField Position μ
  source : MaxwellField Position μ
  curlGraph : Set (MaxwellField Position μ × MaxwellField Position μ)
  boundaryCondition : MaxwellField Position μ → MaxwellField Position μ → Prop
  divergenceCondition : MaxwellField Position μ → MaxwellField Position μ → Prop

def MaxwellProblem.IsSolution {Position : Type*} [MeasurableSpace Position]
    {μ : Measure Position} (P : MaxwellProblem Position μ)
    (u : MaxwellGraphState Position μ P.curlGraph) : Prop :=
  u.curlElectric = (Complex.I * (P.frequency : ℂ)) • P.permeability u.magnetic ∧
  u.curlMagnetic = P.source - (Complex.I * (P.frequency : ℂ)) • P.permittivity u.electric ∧
  P.boundaryCondition u.electric u.magnetic ∧ P.divergenceCondition u.electric u.magnetic

abbrev CartesianPoint := Fin 3 → ℝ
abbrev ClassicalVectorField := CartesianPoint → ComplexVector3
/-- Coordinate partial derivatives, over the real spatial coordinates. -/
noncomputable def spatialPartial (f : CartesianPoint → ℂ) (i : Fin 3) (x : CartesianPoint) : ℂ :=
  fderiv ℝ f x (Pi.single i 1)
noncomputable def classicalCurl (E : ClassicalVectorField) (x : CartesianPoint) : ComplexVector3 :=
  !₂[spatialPartial (fun y => E y 2) 1 x - spatialPartial (fun y => E y 1) 2 x,
    spatialPartial (fun y => E y 0) 2 x - spatialPartial (fun y => E y 2) 0 x,
    spatialPartial (fun y => E y 1) 0 x - spatialPartial (fun y => E y 0) 1 x]
noncomputable def classicalDivergence (E : ClassicalVectorField) (x : CartesianPoint) : ℂ :=
  spatialPartial (fun y => E y 0) 0 x + spatialPartial (fun y => E y 1) 1 x +
  spatialPartial (fun y => E y 2) 2 x

/-- Anisotropic constitutive tensors act pointwise on the three complex components. -/
def constitutiveField (a : CartesianPoint → ComplexVector3 →ₗ[ℂ] ComplexVector3)
    (E : ClassicalVectorField) : ClassicalVectorField := fun x => a x (E x)

@[simp] theorem constitutiveField_identity (E : ClassicalVectorField) :
    constitutiveField (fun _ => (LinearMap.id : ComplexVector3 →ₗ[ℂ] ComplexVector3)) E = E := rfl

/-- A concrete classical Maxwell boundary value problem on a specified spatial domain. -/
structure ClassicalMaxwellProblem where
  domain : Set CartesianPoint
  frequency : ℝ
  frequency_pos : 0 < frequency
  epsilon : CartesianPoint → ComplexVector3 →ₗ[ℂ] ComplexVector3
  mu : CartesianPoint → ComplexVector3 →ₗ[ℂ] ComplexVector3
  current : ClassicalVectorField
  charge : CartesianPoint → ℂ
  boundaryCondition : ClassicalVectorField → ClassicalVectorField → Prop

/-- Differentiability is required because fderiv is total outside its natural domain. -/
def ClassicalMaxwellProblem.IsSolution (P : ClassicalMaxwellProblem)
    (E H : ClassicalVectorField) : Prop :=
  Differentiable ℝ E ∧ Differentiable ℝ H ∧
  Differentiable ℝ (constitutiveField P.epsilon E) ∧
  Differentiable ℝ (constitutiveField P.mu H) ∧
  P.boundaryCondition E H ∧ ∀ x ∈ P.domain,
    classicalCurl E x = (Complex.I * (P.frequency : ℂ)) • constitutiveField P.mu H x ∧
    classicalCurl H x = P.current x -
      (Complex.I * (P.frequency : ℂ)) • constitutiveField P.epsilon E x ∧
    classicalDivergence (constitutiveField P.epsilon E) x = P.charge x ∧
    classicalDivergence (constitutiveField P.mu H) x = 0

@[simp] theorem classicalCurl_zero : classicalCurl (fun _ => 0) = fun _ => 0 := by
  funext x
  simp [classicalCurl, spatialPartial]

@[simp] theorem classicalDivergence_zero : classicalDivergence (fun _ => 0) = fun _ => 0 := by
  funext x
  simp [classicalDivergence, spatialPartial]

end GlobalLightfieldTheory
