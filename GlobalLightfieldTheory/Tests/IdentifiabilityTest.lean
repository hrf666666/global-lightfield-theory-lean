module
public import GlobalLightfieldTheory.Channels

@[expose] public section
/- These are algebraic fixtures, not physical or experimental validation. -/
namespace GlobalLightfieldTheory.Tests

open GlobalLightfieldTheory

example {V Y Z : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup Y] [Module ℝ Y] [AddCommGroup Z] [Module ℝ Z]
    (obs : V →ₗ[ℝ] Y) (target : V →ₗ[ℝ] Z) :
    KernelIncluded obs target ↔ SameFiberInvariant obs target :=
  kernelIncluded_iff_sameFiberInvariant obs target

example {V Y Z : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup Y] [Module ℝ Y] [AddCommGroup Z] [Module ℝ Z]
    (obs : V →ₗ[ℝ] Y) (target : V →ₗ[ℝ] Z)
    (h : KernelIncluded obs target) (v : V) (hv : obs v = 0) :
    target v = 0 :=
  first_order_target_invariant obs target h hv

example {V Y Z : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup Y] [Module ℝ Y] [AddCommGroup Z] [Module ℝ Z]
    (obs : V →ₗ[ℝ] Y) (target : V →ₗ[ℝ] Z)
    (h : FactorsThrough obs target) : SameFiberInvariant obs target :=
  factorsThrough_sameFiberInvariant obs target h

example {V Y Z : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup Y] [Module ℝ Y] [AddCommGroup Z] [Module ℝ Z]
    (old : V →ₗ[ℝ] Y) (added : V →ₗ[ℝ] Z) :
    kernel (combined old added) = kernel old ∩ kernel added :=
  kernel_combined old added

example {V Y Z : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup Y] [Module ℝ Y] [AddCommGroup Z] [Module ℝ Z]
    (old : V →ₗ[ℝ] Y) (added : V →ₗ[ℝ] Z) (v : V)
    (hOld : old v = 0) (hAdded : added v ≠ 0) :
    v ∈ kernel old ∧ v ∉ kernel (combined old added) :=
  partial_channel_gain old added v hOld hAdded

-- A concrete old-dark, target-relevant direction is removed, while another
-- target-relevant direction remains dark under the combined observation.
example :
    ∃ old added target : (ℝ × ℝ) →ₗ[ℝ] ℝ,
      (∃ v, old v = 0 ∧ added v ≠ 0 ∧ target v ≠ 0) ∧
      ¬ KernelIncluded (combined old added) target :=
  partial_gain_not_full_identifiability

end GlobalLightfieldTheory.Tests
