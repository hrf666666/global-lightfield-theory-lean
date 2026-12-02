module
public import GlobalLightfieldTheory.Physical.Maxwell
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Tactic.FinCases
@[expose] public section
noncomputable section
namespace GlobalLightfieldTheory

/-- The complex phase argument iωz as a real continuous linear map. -/
def axialPhaseArgument (ω : ℝ) : CartesianPoint →L[ℝ] ℂ :=
  (Complex.I * (ω : ℂ)) •
    (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (2 : Fin 3)))

def axialPhasor (ω : ℝ) (x : CartesianPoint) : ℂ := Complex.exp (axialPhaseArgument ω x)

theorem axialPhasor_hasFDerivAt (ω : ℝ) (x : CartesianPoint) :
    HasFDerivAt (axialPhasor ω) (axialPhasor ω x • axialPhaseArgument ω) x :=
  (axialPhaseArgument ω).hasFDerivAt.cexp

@[simp] theorem axialPhasor_partial_0 (ω : ℝ) (x : CartesianPoint) :
    spatialPartial (axialPhasor ω) 0 x = 0 := by
  rw [spatialPartial, (axialPhasor_hasFDerivAt ω x).fderiv]
  simp [axialPhaseArgument]
@[simp] theorem axialPhasor_partial_1 (ω : ℝ) (x : CartesianPoint) :
    spatialPartial (axialPhasor ω) 1 x = 0 := by
  rw [spatialPartial, (axialPhasor_hasFDerivAt ω x).fderiv]
  simp [axialPhaseArgument]
@[simp] theorem axialPhasor_partial_2 (ω : ℝ) (x : CartesianPoint) :
    spatialPartial (axialPhasor ω) 2 x = Complex.I * (ω : ℂ) * axialPhasor ω x := by
  rw [spatialPartial, (axialPhasor_hasFDerivAt ω x).fderiv]
  simp [axialPhaseArgument, mul_comm]

def vacuumElectric (ω : ℝ) (x : CartesianPoint) : ComplexVector3 := !₂[axialPhasor ω x, 0, 0]
def vacuumMagnetic (ω : ℝ) (x : CartesianPoint) : ComplexVector3 := !₂[0, axialPhasor ω x, 0]

/-- A nonzero transverse plane wave solves the interior Maxwell curl equations exactly,
in homogeneous vacuum units ε=μ=1 and the e^(-iωt) convention. -/
theorem vacuum_plane_wave_curl_E (ω : ℝ) (x : CartesianPoint) :
    classicalCurl (vacuumElectric ω) x = (Complex.I * (ω : ℂ)) • vacuumMagnetic ω x := by
  ext i
  fin_cases i <;> simp [classicalCurl, vacuumElectric, vacuumMagnetic, spatialPartial,
    (axialPhasor_hasFDerivAt ω x).fderiv, axialPhaseArgument, mul_comm]

theorem vacuum_plane_wave_curl_H (ω : ℝ) (x : CartesianPoint) :
    classicalCurl (vacuumMagnetic ω) x = -(Complex.I * (ω : ℂ)) • vacuumElectric ω x := by
  ext i
  fin_cases i <;> simp [classicalCurl, vacuumElectric, vacuumMagnetic, spatialPartial,
    (axialPhasor_hasFDerivAt ω x).fderiv, axialPhaseArgument, mul_comm]

theorem vacuum_plane_wave_div_E (ω : ℝ) (x : CartesianPoint) :
    classicalDivergence (vacuumElectric ω) x = 0 := by
  simp [classicalDivergence, vacuumElectric, spatialPartial,
    (axialPhasor_hasFDerivAt ω x).fderiv, axialPhaseArgument]

theorem vacuum_plane_wave_div_H (ω : ℝ) (x : CartesianPoint) :
    classicalDivergence (vacuumMagnetic ω) x = 0 := by
  simp [classicalDivergence, vacuumMagnetic, spatialPartial,
    (axialPhasor_hasFDerivAt ω x).fderiv, axialPhaseArgument]

theorem vacuumElectric_nonzero (ω : ℝ) : vacuumElectric ω 0 0 = 1 := by
  simp [vacuumElectric, axialPhasor]

theorem vacuumElectric_differentiable (ω : ℝ) : Differentiable ℝ (vacuumElectric ω) := by
  have h : Differentiable ℝ (fun x : CartesianPoint =>
      ![axialPhasor ω x, (0 : ℂ), 0]) := by
    apply differentiable_pi.mpr
    intro i
    fin_cases i
    · exact fun x => (axialPhasor_hasFDerivAt ω x).differentiableAt
    · exact differentiable_const 0
    · exact differentiable_const 0
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℂ)
  exact e.symm.toContinuousLinearMap.differentiable.comp h

theorem vacuumMagnetic_differentiable (ω : ℝ) : Differentiable ℝ (vacuumMagnetic ω) := by
  have h : Differentiable ℝ (fun x : CartesianPoint =>
      ![(0 : ℂ), axialPhasor ω x, 0]) := by
    apply differentiable_pi.mpr
    intro i
    fin_cases i
    · exact differentiable_const 0
    · exact fun x => (axialPhasor_hasFDerivAt ω x).differentiableAt
    · exact differentiable_const 0
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℂ)
  exact e.symm.toContinuousLinearMap.differentiable.comp h

/-- A homogeneous interior problem; this deliberately imposes no cavity boundary condition. -/
def vacuumInteriorProblem (domain : Set CartesianPoint) (ω : ℝ) (hω : 0 < ω) :
    ClassicalMaxwellProblem where
  domain := domain
  frequency := ω
  frequency_pos := hω
  epsilon := fun _ => LinearMap.id
  mu := fun _ => LinearMap.id
  current := fun _ => 0
  charge := fun _ => 0
  boundaryCondition := fun _ _ => True

/-- A concrete, nonzero exact solution of the declared homogeneous interior problem. -/
theorem vacuum_plane_wave_solution (domain : Set CartesianPoint) (ω : ℝ) (hω : 0 < ω) :
    (vacuumInteriorProblem domain ω hω).IsSolution (vacuumElectric ω) (vacuumMagnetic ω) := by
  refine ⟨vacuumElectric_differentiable ω, vacuumMagnetic_differentiable ω, ?_, ?_, trivial, ?_⟩
  · simpa [vacuumInteriorProblem, constitutiveField_identity] using vacuumElectric_differentiable ω
  · simpa [vacuumInteriorProblem, constitutiveField_identity] using vacuumMagnetic_differentiable ω
  · intro x hx
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [vacuumInteriorProblem, constitutiveField_identity] using vacuum_plane_wave_curl_E ω x
    · simpa [vacuumInteriorProblem, constitutiveField_identity] using vacuum_plane_wave_curl_H ω x
    · simpa [vacuumInteriorProblem, constitutiveField_identity] using vacuum_plane_wave_div_E ω x
    · simpa [vacuumInteriorProblem, constitutiveField_identity] using vacuum_plane_wave_div_H ω x

end GlobalLightfieldTheory
