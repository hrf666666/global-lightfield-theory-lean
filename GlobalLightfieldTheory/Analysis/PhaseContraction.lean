module
public import GlobalLightfieldTheory.Physical.MaxwellWeightedEnergy
@[expose] public section
noncomputable section
open MeasureTheory
namespace GlobalLightfieldTheory

/-- A measurable complex phase with modulus at most one preserves finite field energy. -/
theorem bounded_phase_memLp {P : Type*} [MeasurableSpace P] {ν : Measure P}
    (g : P → ℂ) (hg : AEStronglyMeasurable g ν) (hphase : ∀ᵐ x ∂ν, ‖g x‖ ≤ 1)
    (u : MaxwellEnergyField P ν) : MemLp (fun x => g x • u x) 2 ν := by
  apply (Lp.memLp u).mono (hg.smul (Lp.memLp u).aestronglyMeasurable)
  filter_upwards [hphase] with x hx
  change ‖g x • u x‖ ≤ ‖u x‖
  rw [norm_smul]
  calc
    ‖g x‖ * ‖u x‖ ≤ 1 * ‖u x‖ := mul_le_mul_of_nonneg_right hx (norm_nonneg _)
    _ = ‖u x‖ := one_mul _

/-- Pointwise phase multiplication is defined on L² equivalence classes, not by point sampling. -/
def boundedPhaseL2 {P : Type*} [MeasurableSpace P] {ν : Measure P}
    (g : P → ℂ) (hg : AEStronglyMeasurable g ν) (hphase : ∀ᵐ x ∂ν, ‖g x‖ ≤ 1)
    (u : MaxwellEnergyField P ν) : MaxwellEnergyField P ν :=
  (bounded_phase_memLp g hg hphase u).toLp (fun x => g x • u x)

theorem boundedPhaseL2_apply_ae {P : Type*} [MeasurableSpace P] {ν : Measure P}
    (g : P → ℂ) (hg : AEStronglyMeasurable g ν) (hphase : ∀ᵐ x ∂ν, ‖g x‖ ≤ 1)
    (u : MaxwellEnergyField P ν) :
    ∀ᵐ x ∂ν, boundedPhaseL2 g hg hphase u x = g x • u x :=
  (bounded_phase_memLp g hg hphase u).coeFn_toLp

theorem boundedPhaseL2_norm_le {P : Type*} [MeasurableSpace P] {ν : Measure P}
    (g : P → ℂ) (hg : AEStronglyMeasurable g ν) (hphase : ∀ᵐ x ∂ν, ‖g x‖ ≤ 1)
    (u : MaxwellEnergyField P ν) : ‖boundedPhaseL2 g hg hphase u‖ ≤ ‖u‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [boundedPhaseL2_apply_ae g hg hphase u, hphase] with x he hx
  rw [he, norm_smul]
  calc
    ‖g x‖ * ‖u x‖ ≤ 1 * ‖u x‖ := mul_le_mul_of_nonneg_right hx (norm_nonneg _)
    _ = ‖u x‖ := one_mul _

/-- The dual material-energy residual cannot increase under an attenuating phase. -/
theorem bounded_phase_dual_residual_le {P : Type*} [MeasurableSpace P] {ν : Measure P}
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (g : P → ℂ) (hg : AEStronglyMeasurable g ν) (hphase : ∀ᵐ x ∂ν, ‖g x‖ ≤ 1)
    (R S : MaxwellEnergyField P ν) :
    maxwellDualResidualNorm a b (boundedPhaseL2 g hg hphase R) (boundedPhaseL2 g hg hphase S) ≤
      maxwellDualResidualNorm a b R S := by
  unfold maxwellDualResidualNorm
  apply Real.sqrt_le_sqrt
  apply add_le_add
  · exact (div_le_div_iff_of_pos_right ha).mpr
      ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (boundedPhaseL2_norm_le g hg hphase R))
  · exact (div_le_div_iff_of_pos_right hb).mpr
      ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (boundedPhaseL2_norm_le g hg hphase S))

end GlobalLightfieldTheory
