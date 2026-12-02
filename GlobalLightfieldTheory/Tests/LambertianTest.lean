module
public import GlobalLightfieldTheory.Physical.Lambertian
public section
open GlobalLightfieldTheory
example : projectedCosineMeasure Set.univ = ENNReal.ofReal Real.pi :=
  projectedCosineMeasure_mass
example (ρ : ℝ) : (∫ _w, lambertianBRDF ρ ∂projectedCosineMeasure) = ρ :=
  lambertian_integral ρ
example (ρ c : ℝ) (h : (∫ _w, c ∂projectedCosineMeasure) = ρ) :
    c = ρ / Real.pi := constant_brdf_unique ρ c h
