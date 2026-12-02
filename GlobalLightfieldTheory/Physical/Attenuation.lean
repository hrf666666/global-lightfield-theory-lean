module
public import GlobalLightfieldTheory.Physical.Spaces
public import GlobalLightfieldTheory.Analysis.Resolvent
public import Mathlib.Tactic.NormNum
@[expose] public section
noncomputable section
namespace GlobalLightfieldTheory

/-- A passive transport T followed by uniform loss q. The L² contraction of T
is an explicit Schur/invariance obligation; BSDF passivity alone does not imply it. -/
def attenuatedTransport {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (q : ℝ) (T : X →L[ℝ] X) : X →L[ℝ] X := q • T

theorem attenuatedTransport_gap {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (q : ℝ) (T : X →L[ℝ] X) (hq0 : 0 ≤ q) (hq1 : q < 1) (hT : ‖T‖ ≤ 1) :
    ‖attenuatedTransport q T‖ < 1 := by
  have h : ‖attenuatedTransport q T‖ ≤ q := by
    calc
      ‖attenuatedTransport q T‖ ≤ ‖q‖ * ‖T‖ := by
        simpa only [attenuatedTransport] using norm_smul_le q T
      _ ≤ q * 1 := by simpa only [Real.norm_eq_abs, abs_of_nonneg hq0] using
          mul_le_mul_of_nonneg_left hT hq0
      _ = q := mul_one _
  exact h.trans_lt hq1

/-- An explicit nonzero loss model on the position-direction L² space. -/
def halfAbsorbingField {P D : Type*} [MeasurableSpace P] [MeasurableSpace D]
    (μP : MeasureTheory.Measure P) (μD : MeasureTheory.Measure D) :
    LightField P D μP μD →L[ℝ] LightField P D μP μD :=
  attenuatedTransport (1 / 2) (ContinuousLinearMap.id ℝ _)

theorem halfAbsorbingField_gap {P D : Type*} [MeasurableSpace P] [MeasurableSpace D]
    (μP : MeasureTheory.Measure P) (μD : MeasureTheory.Measure D) :
    ‖halfAbsorbingField μP μD‖ < 1 := by
  apply attenuatedTransport_gap
  · norm_num
  · norm_num
  · exact ContinuousLinearMap.norm_id_le

/-- The L² model now satisfies a proved spectral gap, so the infinite-dimensional
transport theorem applies without a separately postulated gap. -/
theorem halfAbsorbingField_unique {P D : Type*} [MeasurableSpace P] [MeasurableSpace D]
    (μP : MeasureTheory.Measure P) (μD : MeasureTheory.Measure D)
    (s : LightField P D μP μD) :
    ∃! u, u - halfAbsorbingField μP μD u = s := by
  apply transport_exists_unique (halfAbsorbingField μP μD) 1
  simpa only [pow_one] using halfAbsorbingField_gap μP μD
end GlobalLightfieldTheory
