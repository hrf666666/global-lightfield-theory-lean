module
public import GlobalLightfieldTheory.Physical.HemisphereProjection
@[expose] public section
open GlobalLightfieldTheory MeasureTheory
example : canonicalProjectedCosineMeasure = projectedCosineMeasure :=
  canonicalProjectedCosineMeasure_eq_disk
example (ρ : ℝ) :
    (∫ _w : UnitDirection, lambertianBRDF ρ ∂canonicalSolidAngle.withDensity
      (fun w => ENNReal.ofReal (w.val 2))) = ρ := lambertian_canonical_sphere ρ
example (p : Position3) (hp : p ∈ hemisphereConeDomain) :
    (hemisphereConeDerivative p).det = p 2 ^ 2 / hemisphereConeHeight p :=
  hemisphereConeDerivative_det p hp
