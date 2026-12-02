module
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Normed.Operator.Completeness
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
@[expose] public section
noncomputable section
open Filter Finset
open scoped Topology
namespace GlobalLightfieldTheory

/-- Polynomial block containing event orders 0,...,r-1. Multiplication can be noncommutative. -/
def eventBlock {A : Type*} [Ring A] (K : A) (r : ℕ) : A := ∑ j ∈ range r, K ^ j

/-- A geometric series of whole r-event blocks. -/
def blockResolvent {A : Type*} [NormedRing A] (K : A) (r : ℕ) : A :=
  eventBlock K r * ∑' m : ℕ, (K ^ r) ^ m

theorem block_series_summable {A : Type*} [NormedRing A] [CompleteSpace A]
    (K : A) (r : ℕ) (h : ‖K ^ r‖ < 1) : Summable (fun m : ℕ => (K ^ r) ^ m) :=
  summable_geometric_of_norm_lt_one h

/-- Left inverse from the r-step spectral-gap hypothesis, on any Banach ring. -/
theorem blockResolvent_left {A : Type*} [NormedRing A] [CompleteSpace A]
    (K : A) (r : ℕ) (h : ‖K ^ r‖ < 1) : (1 - K) * blockResolvent K r = 1 := by
  unfold blockResolvent eventBlock
  rw [← mul_assoc, mul_neg_geom_sum, mul_neg_geom_series (K ^ r) h]

theorem blockResolvent_right {A : Type*} [NormedRing A] [CompleteSpace A]
    (K : A) (r : ℕ) (h : ‖K ^ r‖ < 1) : blockResolvent K r * (1 - K) = 1 := by
  let T : A := ∑' m : ℕ, (K ^ r) ^ m
  have hright : (T * eventBlock K r) * (1 - K) = 1 := by
    rw [mul_assoc]
    change T * ((∑ j ∈ range r, K ^ j) * (1 - K)) = 1
    rw [geom_sum_mul_neg]
    exact geom_series_mul_neg (K ^ r) h
  have heq : T * eventBlock K r = blockResolvent K r := by
    calc
      T * eventBlock K r = (T * eventBlock K r) * 1 := (mul_one _).symm
      _ = (T * eventBlock K r) * ((1 - K) * blockResolvent K r) := by
        rw [blockResolvent_left K r h]
      _ = ((T * eventBlock K r) * (1 - K)) * blockResolvent K r := (mul_assoc _ _ _).symm
      _ = blockResolvent K r := by rw [hright, one_mul]
  rw [← heq]
  exact hright

/-- Norm bound corresponding to UT7; q bounds the r-step event block. -/
theorem blockResolvent_norm_le {A : Type*} [NormedRing A] [NormOneClass A]
    [CompleteSpace A] (K : A) (r : ℕ) (q : ℝ) (hq : q < 1) (h : ‖K ^ r‖ ≤ q) :
    ‖blockResolvent K r‖ ≤ (∑ j ∈ range r, ‖K ^ j‖) / (1 - q) := by
  have hh : ‖K ^ r‖ < 1 := h.trans_lt hq
  have hT : ‖∑' m : ℕ, (K ^ r) ^ m‖ ≤ (1 - q)⁻¹ := by
    have ht := tsum_geometric_le_of_norm_lt_one (K ^ r) hh
    have hi : (1 - ‖K ^ r‖)⁻¹ ≤ (1 - q)⁻¹ := by
      apply (inv_le_inv₀ (sub_pos.mpr hh) (sub_pos.mpr hq)).mpr
      linarith
    simpa only [norm_one, sub_self, zero_add] using ht.trans
      (by simpa only [norm_one, sub_self, zero_add] using hi)
  calc
    ‖blockResolvent K r‖ ≤ ‖eventBlock K r‖ * ‖∑' m : ℕ, (K ^ r) ^ m‖ := norm_mul_le _ _
    _ ≤ (∑ j ∈ range r, ‖K ^ j‖) * (1 - q)⁻¹ :=
      mul_le_mul (norm_sum_le _ _) hT (norm_nonneg _) (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
    _ = (∑ j ∈ range r, ‖K ^ j‖) / (1 - q) := (div_eq_mul_inv _ _).symm

/-- Existence and uniqueness for a possibly infinite-dimensional state space. -/
theorem transport_exists_unique {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (K : X →L[ℝ] X) (r : ℕ)
    (h : ‖K ^ r‖ < 1) (s : X) : ∃! u, u - K u = s := by
  let R := blockResolvent K r
  have hleft : (1 - K) * R = 1 := blockResolvent_left K r h
  have hright : R * (1 - K) = 1 := blockResolvent_right K r h
  refine ⟨R s, ?_, ?_⟩
  · have hv := congrArg (fun T : X →L[ℝ] X => T s) hleft
    simpa using hv
  · intro u hu
    have hv := congrArg (fun T : X →L[ℝ] X => T u) hright
    have heu : (1 - K) u = s := by simpa using hu
    change R ((1 - K) u) = u at hv
    rw [heu] at hv
    exact hv.symm

/-- Absolute summability of all event orders, not only grouped blocks. -/
theorem event_series_summable {A : Type*} [NormedRing A] [NormOneClass A] [CompleteSpace A]
    (K : A) (r : ℕ) (hr : 0 < r) (h : ‖K ^ r‖ < 1) :
    Summable (fun n : ℕ => K ^ n) := by
  have : NeZero r := ⟨Nat.ne_of_gt hr⟩
  let g : Fin r × ℕ → ℝ := fun p => ‖K ^ (p.1 : ℕ)‖ * ‖K ^ r‖ ^ p.2
  have hg : Summable g := by
    apply (summable_prod_of_nonneg (fun p => mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _))).mpr
    constructor
    · intro j
      change Summable (fun m : ℕ => ‖K ^ (j : ℕ)‖ * ‖K ^ r‖ ^ m)
      exact (summable_geometric_of_lt_one (norm_nonneg (K ^ r)) h).mul_left ‖K ^ (j : ℕ)‖
    · exact Summable.of_finite
  have hb : Summable (fun p : Fin r × ℕ => K ^ (p.2 * r + (p.1 : ℕ))) := by
    apply hg.of_norm_bounded
    intro p
    dsimp [g]
    rw [Nat.mul_comm p.2 r, pow_add, pow_mul]
    calc
      ‖(K ^ r) ^ p.2 * K ^ (p.1 : ℕ)‖ ≤ ‖(K ^ r) ^ p.2‖ * ‖K ^ (p.1 : ℕ)‖ := norm_mul_le _ _
      _ ≤ ‖K ^ r‖ ^ p.2 * ‖K ^ (p.1 : ℕ)‖ :=
        mul_le_mul_of_nonneg_right (norm_pow_le _ _) (norm_nonneg _)
      _ = ‖K ^ (p.1 : ℕ)‖ * ‖K ^ r‖ ^ p.2 := mul_comm _ _
  let e : (Fin r × ℕ) ≃ ℕ := (Equiv.prodComm (Fin r) ℕ).trans (Nat.divModEquiv r).symm
  apply e.summable_iff.mp
  change Summable (fun p : Fin r × ℕ => K ^ (p.2 * r + (p.1 : ℕ)))
  exact hb

/-- UT8: the ordinary Neumann series, summed in the Banach ring, equals UT7. -/
theorem event_series_hasSum {A : Type*} [NormedRing A] [NormOneClass A] [CompleteSpace A]
    (K : A) (r : ℕ) (hr : 0 < r) (h : ‖K ^ r‖ < 1) :
    HasSum (fun n : ℕ => K ^ n) (blockResolvent K r) := by
  have hs := event_series_summable K r hr h
  have heq : (∑' n : ℕ, K ^ n) = blockResolvent K r := by
    calc
      (∑' n : ℕ, K ^ n) = (∑' n : ℕ, K ^ n) * 1 := (mul_one _).symm
      _ = (∑' n : ℕ, K ^ n) * ((1 - K) * blockResolvent K r) := by rw [blockResolvent_left K r h]
      _ = ((∑' n : ℕ, K ^ n) * (1 - K)) * blockResolvent K r := (mul_assoc _ _ _).symm
      _ = blockResolvent K r := by rw [hs.tsum_pow_mul_one_sub, one_mul]
  exact heq ▸ hs.hasSum


/-- Exact finite-order truncation error for the convergent transport resolvent. -/
theorem event_series_remainder {A : Type*} [NormedRing A] [CompleteSpace A]
    (K : A) (r N : ℕ) (h : ‖K ^ r‖ < 1) :
    blockResolvent K r - (∑ j ∈ range N, K ^ j) = blockResolvent K r * K ^ N := by
  have hs : blockResolvent K r * (1 - K ^ N) = (∑ j ∈ range N, K ^ j) := by
    rw [← mul_neg_geom_sum K N, ← mul_assoc, blockResolvent_right K r h, one_mul]
  rw [← hs]
  noncomm_ring

theorem event_series_remainder_norm {A : Type*} [NormedRing A] [CompleteSpace A]
    (K : A) (r N : ℕ) (h : ‖K ^ r‖ < 1) :
    ‖blockResolvent K r - (∑ j ∈ range N, K ^ j)‖ ≤ ‖blockResolvent K r‖ * ‖K ^ N‖ := by
  rw [event_series_remainder K r N h]
  exact norm_mul_le _ _

end GlobalLightfieldTheory
