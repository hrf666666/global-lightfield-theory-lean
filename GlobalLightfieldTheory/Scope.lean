module
public import Lean

@[expose] public section
/-!
# Formalization scope

These administrative status flags are not proofs of physics.
The conditional residual bridge and exact homogeneous plane wave are in
Analysis/Bridge.lean and Physical/PlaneWave.lean.
The statuses below make the boundary explicit: the project proves abstract
algebraic consequences and leaves Maxwell bridges, experiments, and independent
GT validation as unformalized contracts.
-/
namespace GlobalLightfieldTheory

inductive FormalizationStatus
  | provedAbstract
  | conditional
  | notFormalized

def maxwellBridgeStatus : FormalizationStatus := .notFormalized
def experimentalValidationStatus : FormalizationStatus := .notFormalized
def independentGroundTruthStatus : FormalizationStatus := .notFormalized

theorem maxwell_bridge_not_claimed : maxwellBridgeStatus = .notFormalized := by rfl
theorem experimental_validation_not_claimed : experimentalValidationStatus = .notFormalized := by rfl
theorem independent_ground_truth_not_claimed : independentGroundTruthStatus = .notFormalized := by rfl

end GlobalLightfieldTheory

