import Lean

/-!
# Formalization scope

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

