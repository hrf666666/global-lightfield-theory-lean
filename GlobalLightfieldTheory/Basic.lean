module
public import Lean

@[expose] public section
/-!
# Basic carriers for the abstract light-field theory

These aliases intentionally do not encode a physical discretization.  They
only provide typed carriers used by the abstract transport and observation
interfaces.
-/
namespace GlobalLightfieldTheory

abbrev Field (α : Type) := α
abbrev Target (α : Type) := α
abbrev Observation (α : Type) := α

end GlobalLightfieldTheory


