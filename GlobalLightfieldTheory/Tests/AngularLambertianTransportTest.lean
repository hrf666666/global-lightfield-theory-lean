module
public import GlobalLightfieldTheory.Physical.AngularLambertianTransport
@[expose] public section
noncomputable section
open MeasureTheory
namespace GlobalLightfieldTheory.Tests.AngularLambertianTransport
open GlobalLightfieldTheory

example : AngularLambertianField = Lp ℝ 2 polarizedLambertianCosineMeasure := rfl

example : ∀ᵐ w ∂polarizedLambertianCosineMeasure,
    angularLambertianMode w = 1 / Real.sqrt Real.pi := angularLambertianMode_ae

example : ‖angularLambertianMode‖ = 1 := angularLambertianMode_norm

example (ρ : ℝ) (f : AngularLambertianField) :
    angularLambertianTransport ρ f = (ρ * inner ℝ angularLambertianMode f) • angularLambertianMode :=
  angularLambertianTransport_apply ρ f

example (ρ : ℝ) (f : AngularLambertianField) :
    ∀ᵐ wo ∂polarizedLambertianCosineMeasure,
      angularLambertianTransport ρ f wo = (ρ / Real.pi) *
        (∫ wi, f wi ∂polarizedLambertianCosineMeasure) :=
  angularLambertianTransport_ae ρ f

example (ρ : ℝ) (hρ : 0 ≤ ρ) (f : AngularLambertianField) :
    ∀ᵐ wo ∂polarizedLambertianCosineMeasure,
      angularLambertianTransport ρ f wo = polarizedLambertianOutgoing ρ hρ
        (fun wi => ![f wi, 0, 0, 0]) wo 0 :=
  angularLambertianTransport_ae_outgoing ρ hρ f

example (ρ : ℝ) : angularLambertianTransport ρ ^ 2 = ρ • angularLambertianTransport ρ :=
  angularLambertianTransport_sq ρ

example : angularLambertianTransport 1 ^ 2 = angularLambertianTransport 1 := by
  simpa using angularLambertianTransport_sq 1

example : angularLambertianTransport 0 = 0 := angularLambertianTransport_zero

example : ‖angularLambertianTransport 0‖ = 0 := by
  rw [angularLambertianTransport_norm]
  norm_num

example : ‖angularLambertianTransport (1 / 2 : ℝ)‖ = 1 / 2 := by
  rw [angularLambertianTransport_norm]
  norm_num

example : ‖angularLambertianTransport 1‖ = 1 := by
  rw [angularLambertianTransport_norm]
  norm_num

example : ‖angularLambertianTransport 2‖ = 2 := by
  rw [angularLambertianTransport_norm]
  norm_num

example : ¬ ‖angularLambertianTransport 1‖ < 1 := by
  rw [angularLambertianTransport_norm]
  norm_num

example : angularLambertianTransport (1 / 2 : ℝ) angularLambertianMode =
    (1 / 2 : ℝ) • angularLambertianMode := angularLambertianTransport_mode _

example (f : AngularLambertianField) : Integrable f polarizedLambertianCosineMeasure :=
  angularLambertianField_integrable f

example : HasSum (fun n : ℕ => angularLambertianTransport (1 / 2 : ℝ) ^ n)
    (blockResolvent (angularLambertianTransport (1 / 2 : ℝ)) 1) :=
  angularLambertianTransport_neumann _ (by norm_num) (by norm_num)

example (s : AngularLambertianField) :
    ∃! u, u - angularLambertianTransport (1 / 2 : ℝ) u = s :=
  angularLambertianTransport_exists_unique _ (by norm_num) (by norm_num) s

example : ‖blockResolvent (angularLambertianTransport (1 / 2 : ℝ)) 1‖ ≤ 2 := by
  have h := angularLambertianTransport_resolvent_norm_le (1 / 2 : ℝ) (by norm_num) (by norm_num)
  norm_num at h
  exact h

end GlobalLightfieldTheory.Tests.AngularLambertianTransport

#print axioms GlobalLightfieldTheory.angularLambertianMode_inner_self
#print axioms GlobalLightfieldTheory.angularLambertianMode_norm
#print axioms GlobalLightfieldTheory.angularLambertianTransport_ae
#print axioms GlobalLightfieldTheory.angularLambertianTransport_sq
#print axioms GlobalLightfieldTheory.angularLambertianTransport_norm
#print axioms GlobalLightfieldTheory.angularLambertianTransport_neumann
#print axioms GlobalLightfieldTheory.angularLambertianTransport_exists_unique
