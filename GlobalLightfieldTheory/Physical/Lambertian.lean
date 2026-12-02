module
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.Ring
@[expose] public section
noncomputable section
open MeasureTheory
namespace GlobalLightfieldTheory

abbrev ProjectedHemisphere := EuclideanSpace ℝ (Fin 2)
/-- Orthographic projected cosine measure: dA = cos θ dω in disk coordinates.
This definition does not claim a separately verified sphere-chart change of variables. -/
noncomputable def projectedCosineMeasure : Measure ProjectedHemisphere :=
  volume.restrict (Metric.ball 0 1)

theorem projectedCosineMeasure_mass :
    projectedCosineMeasure Set.univ = ENNReal.ofReal Real.pi := by
  simp [projectedCosineMeasure, EuclideanSpace.volume_ball_fin_two]

noncomputable instance projectedCosineMeasure_finite : IsFiniteMeasure projectedCosineMeasure :=
  ⟨by rw [projectedCosineMeasure_mass]; exact ENNReal.ofReal_lt_top⟩

def lambertianBRDF (ρ : ℝ) : ℝ := ρ / Real.pi

theorem lambertianBRDF_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) : 0 ≤ lambertianBRDF ρ :=
  div_nonneg hρ Real.pi_pos.le

theorem constant_brdf_integral (c : ℝ) :
    (∫ _w, c ∂projectedCosineMeasure) = Real.pi * c := by
  rw [integral_const]
  simp [Measure.real, projectedCosineMeasure_mass, Real.pi_pos.le, smul_eq_mul]

/-- Energy normalization of the Lambertian BRDF. -/
theorem lambertian_integral (ρ : ℝ) :
    (∫ _w, lambertianBRDF ρ ∂projectedCosineMeasure) = ρ := by
  rw [constant_brdf_integral]
  unfold lambertianBRDF
  field_simp

/-- Direction independence and energy reflectance uniquely determine ρ/π. -/
theorem constant_brdf_unique (ρ c : ℝ)
    (h : (∫ _w, c ∂projectedCosineMeasure) = ρ) : c = ρ / Real.pi := by
  rw [constant_brdf_integral] at h
  apply (eq_div_iff Real.pi_ne_zero).mpr
  simpa only [mul_comm] using h

/-- The cosine-weighted solid-angle integral written explicitly in polar coordinates,
with surface element sin θ dθ dφ. -/
def hemisphereCosineIntegral (c : ℝ) : ℝ :=
  ∫ _φ in (0 : ℝ)..(2 * Real.pi), ∫ θ in (0 : ℝ)..(Real.pi / 2), c * (Real.sin θ * Real.cos θ)

/-- Direct spherical-coordinate normalization, independent of the disk area proof. -/
theorem hemisphereCosineIntegral_const (c : ℝ) : hemisphereCosineIntegral c = Real.pi * c := by
  unfold hemisphereCosineIntegral
  simp [intervalIntegral.integral_const_mul, integral_sin_mul_cos₁]
  ring

theorem lambertian_hemisphere_integral (ρ : ℝ) :
    hemisphereCosineIntegral (lambertianBRDF ρ) = ρ := by
  rw [hemisphereCosineIntegral_const]
  unfold lambertianBRDF
  field_simp

theorem lambertian_passive {ρ : ℝ} (hρ : ρ ≤ 1) :
    hemisphereCosineIntegral (lambertianBRDF ρ) ≤ 1 := by
  simpa only [lambertian_hemisphere_integral] using hρ

end GlobalLightfieldTheory
