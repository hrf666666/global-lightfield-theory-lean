module
public import GlobalLightfieldTheory.Basic
public import GlobalLightfieldTheory.Transport
public import GlobalLightfieldTheory.Lambertian

@[expose] public section
open GlobalLightfieldTheory

example (α : Type) (a : α) : (LambertianBSDF.toBSDF a).response () = a := by rfl

