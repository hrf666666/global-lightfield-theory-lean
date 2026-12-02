module
public import GlobalLightfieldTheory.Physical.Lambertian
public import GlobalLightfieldTheory.Physical.BSDF
@[expose] public section
noncomputable section
open MeasureTheory
namespace GlobalLightfieldTheory

/-- The proved Lambertian law instantiates the measurable passive BSDF interface. -/
def lambertianKernel (Position : Type*) [MeasurableSpace Position]
    (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    BSDFKernel Position ProjectedHemisphere projectedCosineMeasure where
  reflection := fun _ _ _ => lambertianBRDF ρ
  transmission := fun _ _ _ => 0
  reflection_measurable := measurable_const
  transmission_measurable := measurable_const
  reflection_nonneg := fun _ _ _ => lambertianBRDF_nonneg hρ0
  transmission_nonneg := fun _ _ _ => le_refl 0
  energy_integrable := fun _ _ => by simpa only [add_zero] using
    (integrable_const (lambertianBRDF ρ) : Integrable (fun _ : ProjectedHemisphere =>
      lambertianBRDF ρ) projectedCosineMeasure)
  passive := fun _ _ => by simpa only [add_zero, lambertian_integral] using hρ1

/-- Radiance equals rho/pi times irradiance, with cosine weight in the incoming measure. -/
theorem lambertianKernel_outgoing (Position : Type*) [MeasurableSpace Position]
    (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (x : Position)
    (L : ProjectedHemisphere → ℝ) (wo : ProjectedHemisphere) :
    (lambertianKernel Position ρ hρ0 hρ1).outgoing x L wo =
      (ρ / Real.pi) * (∫ wi, L wi ∂projectedCosineMeasure) := by
  simp [BSDFKernel.outgoing, lambertianKernel, lambertianBRDF, integral_const_mul]
end GlobalLightfieldTheory
