module
public import Lean

@[expose] public section
/-!
# Abstract transport interface

The fields in this structure are interfaces and assumptions.  This file does
not assert that a particular operator is a Maxwell solution or a validated
ray-tracing approximation.
-/
namespace GlobalLightfieldTheory

structure TransportModel (Θ X Y Z : Type) where
  source : Θ → X
  event : Θ → X → X
  loadedState : Θ → X
  unloadedState : Θ → X
  observation : Θ → X → Y
  target : Θ → X → Z

end GlobalLightfieldTheory


