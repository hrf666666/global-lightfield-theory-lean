module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

@[expose] public section
/-!
# Truncated resolvent/path expansion identities

The theorem in this file is purely algebraic.  It is the finite analogue of
the Neumann/resolvent identity used by the source theory; analytic convergence
of an infinite operator series is intentionally kept as an external contract.
-/
namespace GlobalLightfieldTheory

/-- Finite geometric identity in a commutative ring. -/
theorem finite_geometric_sum {R : Type*} [CommRing R] (K : R) : ∀ n : ℕ,
    (1 - K) * (∑ i ∈ Finset.range n, K ^ i) = 1 - K ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, pow_succ]
      calc
        (1 - K) * (∑ i ∈ Finset.range n, K ^ i + K ^ n) =
            (1 - K) * (∑ i ∈ Finset.range n, K ^ i) + (1 - K) * K ^ n := by ring
        _ = (1 - K ^ n) + (1 - K) * K ^ n := by rw [ih]
        _ = 1 - K ^ n * K := by ring

/-- If the n-step event operator is nilpotent, the truncated series is an inverse. -/
theorem finite_geometric_inverse {R : Type*} [CommRing R] (K : R) (n : ℕ)
    (h : K ^ n = 0) :
    (1 - K) * (∑ i ∈ Finset.range n, K ^ i) = 1 := by
  rw [finite_geometric_sum K n, h, sub_zero]

end GlobalLightfieldTheory





