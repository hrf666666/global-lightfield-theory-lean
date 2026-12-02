module
public import GlobalLightfieldTheory.Physical.HemisphereCone
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Tactic.FieldSimp
@[expose] public section
noncomputable section
namespace GlobalLightfieldTheory

def coneCoordinate (i : Fin 3) : Position3 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) i

def hemisphereConeHeightDerivative (p : Position3) : Position3 →L[ℝ] ℝ :=
  (1 / (2 * hemisphereConeHeight p)) •
    ((0 : Position3 →L[ℝ] ℝ) - (2 * p 0) • coneCoordinate 0 - (2 * p 1) • coneCoordinate 1)

def hemisphereConeDerivative (p : Position3) : Position3 →L[ℝ] Position3 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![
      p 2 • coneCoordinate 0 + p 0 • coneCoordinate 2,
      p 2 • coneCoordinate 1 + p 1 • coneCoordinate 2,
      p 2 • hemisphereConeHeightDerivative p + hemisphereConeHeight p • coneCoordinate 2])

theorem hemisphereConeHeight_pos (p : Position3) (hp : p ∈ hemisphereConeDomain) :
    0 < hemisphereConeHeight p := by
  apply Real.sqrt_pos.mpr
  dsimp [hemisphereConeDomain] at hp
  linarith [hp.1]

theorem hemisphereCone_hasFDerivAt (p : Position3) (hp : p ∈ hemisphereConeDomain) :
    HasFDerivAt hemisphereConeMap (hemisphereConeDerivative p) p := by
  have hc (i : Fin 3) : HasFDerivAt (fun q : Position3 => q i) (coneCoordinate i) p :=
    (coneCoordinate i).hasFDerivAt
  have hbase : HasFDerivAt (fun q : Position3 => 1 - q 0 ^ 2 - q 1 ^ 2)
      ((0 : Position3 →L[ℝ] ℝ) - (2 * p 0) • coneCoordinate 0 - (2 * p 1) • coneCoordinate 1) p := by
    convert! ((hasFDerivAt_const (1 : ℝ) p).sub ((hc 0).pow 2)).sub ((hc 1).pow 2) using 1;
      norm_num [nsmul_eq_mul]
  have hpositive : 0 < 1 - p 0 ^ 2 - p 1 ^ 2 := by
    dsimp [hemisphereConeDomain] at hp
    linarith [hp.1]
  have hh : HasFDerivAt hemisphereConeHeight (hemisphereConeHeightDerivative p) p := by
    convert! hbase.sqrt hpositive.ne' using 1
  have hpi : HasFDerivAt
      (fun q : Position3 => ![q 2 * q 0, q 2 * q 1, q 2 * hemisphereConeHeight q])
      (ContinuousLinearMap.pi ![
        p 2 • coneCoordinate 0 + p 0 • coneCoordinate 2,
        p 2 • coneCoordinate 1 + p 1 • coneCoordinate 2,
        p 2 • hemisphereConeHeightDerivative p + hemisphereConeHeight p • coneCoordinate 2]) p := by
    apply hasFDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact (hc 2).mul (hc 0)
    · exact (hc 2).mul (hc 1)
    · exact (hc 2).mul hh
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.hasFDerivAt.comp p hpi

def hemisphereConeJacobianMatrix (p : Position3) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![p 2, 0, p 0;
     0, p 2, p 1;
     -(p 2 * p 0) / hemisphereConeHeight p, -(p 2 * p 1) / hemisphereConeHeight p, hemisphereConeHeight p]

theorem hemisphereConeDerivative_matrix (p : Position3) (hp : p ∈ hemisphereConeDomain) :
    hemisphereConeDerivative p = (hemisphereConeJacobianMatrix p).toEuclideanLin.toContinuousLinearMap := by
  have hh := hemisphereConeHeight_pos p hp
  ext v i
  fin_cases i <;> simp [hemisphereConeDerivative, hemisphereConeHeightDerivative, coneCoordinate,
    hemisphereConeJacobianMatrix, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    dotProduct, Fin.sum_univ_succ]
  field_simp [hh.ne']
  ring

/-- The radial graph Jacobian is r²/z, the factor needed to relate sphere area and disk area. -/
theorem hemisphereConeDerivative_det (p : Position3) (hp : p ∈ hemisphereConeDomain) :
    (hemisphereConeDerivative p).det = p 2 ^ 2 / hemisphereConeHeight p := by
  have hh := hemisphereConeHeight_pos p hp
  have hrad : (hemisphereConeHeight p) ^ 2 = 1 - p 0 ^ 2 - p 1 ^ 2 := by
    apply Real.sq_sqrt
    dsimp [hemisphereConeDomain] at hp
    linarith [hp.1]
  rw [hemisphereConeDerivative_matrix p hp]
  simp only [LinearMap.det_toContinuousLinearMap, Matrix.toEuclideanLin, LinearMap.det_toLpLin]
  simp [hemisphereConeJacobianMatrix, Matrix.det_fin_three]
  field_simp [hh.ne']
  nlinarith [congrArg (fun z : ℝ => p 2 ^ 2 * z) hrad]
end GlobalLightfieldTheory
