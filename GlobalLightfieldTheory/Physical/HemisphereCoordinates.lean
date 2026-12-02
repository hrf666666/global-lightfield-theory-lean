module
public import GlobalLightfieldTheory.Physical.HemisphereGeometry
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
@[expose] public section
noncomputable section
open MeasureTheory
namespace GlobalLightfieldTheory

/-- Euclidean coordinates split into the projected two-vector and the third coordinate. -/
def hemisphereCoordinateSplit : Position3 ≃ᵐ ProjectedHemisphere × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).trans
      ((MeasurableEquiv.prodComm : ℝ × (Fin 2 → ℝ) ≃ᵐ (Fin 2 → ℝ) × ℝ).trans
        ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).prodCongr (MeasurableEquiv.refl ℝ))))

theorem hemisphereCoordinateSplit_apply (p : Position3) :
    hemisphereCoordinateSplit p = (hemisphereProject p, p 2) := by
  apply Prod.ext
  · ext i
    fin_cases i <;> rfl
  · rfl

theorem hemisphereCoordinateSplit_symm (q : ProjectedHemisphere) (r : ℝ) :
    hemisphereCoordinateSplit.symm (q, r) = WithLp.toLp 2 ![q 0, q 1, r] := by
  apply hemisphereCoordinateSplit.injective
  rw [hemisphereCoordinateSplit.apply_symm_apply, hemisphereCoordinateSplit_apply]
  apply Prod.ext
  · ext i
    fin_cases i <;> rfl
  · rfl

/-- The split preserves the actual Euclidean volume, not a newly assigned measure. -/
theorem hemisphereCoordinateSplit_volume :
    MeasurePreserving hemisphereCoordinateSplit volume volume := by
  have h0 := PiLp.volume_preserving_ofLp (Fin 3)
  have h1 := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) (2 : Fin 3)
  have h2 : MeasurePreserving (MeasurableEquiv.prodComm :
      ℝ × (Fin 2 → ℝ) ≃ᵐ (Fin 2 → ℝ) × ℝ) volume volume := Measure.measurePreserving_swap
  have hi : MeasurePreserving (MeasurableEquiv.refl ℝ) volume volume := by
    change MeasurePreserving (id : ℝ → ℝ) volume volume
    exact ⟨measurable_id, Measure.map_id⟩
  have h3 := (PiLp.volume_preserving_toLp (Fin 2)).prod hi
  exact h3.comp (h2.comp (h1.comp h0))
end GlobalLightfieldTheory
