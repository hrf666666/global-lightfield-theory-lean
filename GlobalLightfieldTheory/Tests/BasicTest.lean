import GlobalLightfieldTheory.Basic
import GlobalLightfieldTheory.Transport
import GlobalLightfieldTheory.Lambertian

open GlobalLightfieldTheory

example (α : Type) (a : α) : (LambertianBSDF.toBSDF a).response () = a := by rfl

