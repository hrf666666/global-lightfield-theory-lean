module
public import GlobalLightfieldTheory.Physical.Spaces
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
@[expose] public section
noncomputable section
open MeasureTheory
namespace GlobalLightfieldTheory

instance unitDirectionBorelSpace : BorelSpace UnitDirection := ⟨rfl⟩

def directionOfSphere (w : Metric.sphere (0 : Position3) 1) : UnitDirection :=
  ⟨w.val, by simpa only [Metric.mem_sphere, dist_zero_right] using w.property⟩

theorem directionOfSphere_continuous : Continuous directionOfSphere :=
  continuous_subtype_val.subtype_mk _

theorem directionOfSphere_measurable : Measurable directionOfSphere :=
  directionOfSphere_continuous.measurable

/-- The canonical solid-angle measure induced from 3D Euclidean volume. -/
def canonicalSolidAngle : Measure UnitDirection :=
  (volume : Measure Position3).toSphere.map directionOfSphere

/-- The sphere carries solid angle 4π; no arbitrary angular measure is required. -/
theorem canonicalSolidAngle_mass : canonicalSolidAngle Set.univ = ENNReal.ofReal (4 * Real.pi) := by
  rw [canonicalSolidAngle, Measure.map_apply directionOfSphere_measurable MeasurableSet.univ]
  simp only [Set.preimage_univ, Measure.toSphere_apply_univ]
  have hvol : (volume : Measure Position3) (Metric.ball 0 1) = ENNReal.ofReal (Real.pi * 4 / 3) := by
    simp [Position3]
  have hdim : Module.finrank ℝ Position3 = 3 := by simp [Position3]
  rw [hdim, hvol]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

/-- The requested Ω×S² field, with restricted spatial volume and canonical angular measure. -/
abbrev SceneLightField (Ω : Set Position3) :=
  LightField Position3 UnitDirection (volume.restrict Ω) canonicalSolidAngle
end GlobalLightfieldTheory
