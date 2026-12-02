module
public import Lean

@[expose] public section
/-!
# Lambertian inclusion

A Lambertian response is represented as a constant outgoing response.  The
construction below is deliberately an abstract BSDF interface: no claim about
real-material calibration is encoded here.
-/
namespace GlobalLightfieldTheory

structure BSDF (Incoming Outgoing : Type) where
  response : Incoming → Outgoing

structure LambertianBSDF (Albedo : Type) where
  albedo : Albedo

namespace LambertianBSDF

/-- Embed a constant albedo into the general BSDF interface. -/
def toBSDF {Albedo : Type} (albedo : Albedo) : BSDF Unit Albedo :=
  { response := fun _ => albedo }

theorem toBSDF_response {Albedo : Type} (albedo : Albedo) :
    (toBSDF albedo).response () = albedo := by rfl

theorem structure_toBSDF_response {Albedo : Type} (b : LambertianBSDF Albedo) :
    (toBSDF b.albedo).response () = b.albedo := by rfl

end LambertianBSDF

end GlobalLightfieldTheory


