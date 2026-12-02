module
public import Mathlib.Algebra.Module.LinearMap.Basic

@[expose] public section
/-!
# Kernel-based identifiability interfaces

These definitions are intentionally algebraic.  They formalize statements about
linearized observation and target maps; they do not assert a Maxwell bridge,
material validation, independent ground truth, or universal finite-view
recovery.
-/
namespace GlobalLightfieldTheory

section Kernels

variable {R V W : Type*}
variable [Ring R] [AddCommGroup V] [Module R V]
variable [AddCommGroup W] [Module R W]

/-- The zero set of a linear observation or target map. -/
def kernel (f : V →ₗ[R] W) : Set V := {v | f v = 0}

/-- Every observation-dark direction is also target-dark. -/
def KernelIncluded (observation : V →ₗ[R] W)
    {T : Type*} [AddCommGroup T] [Module R T]
    (target : V →ₗ[R] T) : Prop :=
  ∀ v, v ∈ kernel observation → v ∈ kernel target

/-- The target is constant on every observation fiber. -/
def SameFiberInvariant (observation : V →ₗ[R] W)
    {T : Type*} [AddCommGroup T] [Module R T]
    (target : V →ₗ[R] T) : Prop :=
  ∀ u v, observation u = observation v → target u = target v

/-- A possibly nonlinear decoder factors the target through the observation. -/
def FactorsThrough (observation : V →ₗ[R] W)
    {T : Type*} [AddCommGroup T] [Module R T]
    (target : V →ₗ[R] T) : Prop :=
  ∃ decode : W → T, ∀ v, target v = decode (observation v)

/-- A given decoder entails constancy on observation fibers. -/
theorem factorsThrough_sameFiberInvariant
    {T : Type*} [AddCommGroup T] [Module R T]
    (observation : V →ₗ[R] W) (target : V →ₗ[R] T)
    (h : FactorsThrough observation target) : SameFiberInvariant observation target := by
  obtain ⟨decode, hdecode⟩ := h
  intro u v huv
  calc
    target u = decode (observation u) := hdecode u
    _ = decode (observation v) := congrArg decode huv
    _ = target v := (hdecode v).symm
/--
Kernel inclusion is equivalent to first-order target invariance along
observation fibers for linear maps.
-/
theorem kernelIncluded_iff_sameFiberInvariant
    {T : Type*} [AddCommGroup T] [Module R T]
    (observation : V →ₗ[R] W) (target : V →ₗ[R] T) :
    KernelIncluded observation target ↔ SameFiberInvariant observation target := by
  constructor
  · intro h u v huv
    have hObservation : observation (u - v) = 0 := by
      rw [map_sub, huv, sub_self]
    have hTarget : target (u - v) = 0 := h (u - v) hObservation
    rw [map_sub] at hTarget
    exact sub_eq_zero.mp hTarget
  · intro h v hv
    change observation v = 0 at hv
    have hFiber : observation v = observation 0 := by
      calc
        observation v = 0 := hv
        _ = observation 0 := (map_zero observation).symm
    have hTarget : target v = target 0 := h v 0 hFiber
    change target v = 0
    simpa using hTarget

/--
A direct first-order target-invariance consequence of kernel inclusion.
-/
theorem first_order_target_invariant
    {T : Type*} [AddCommGroup T] [Module R T]
    (observation : V →ₗ[R] W) (target : V →ₗ[R] T)
    (h : KernelIncluded observation target) {v : V}
    (hv : v ∈ kernel observation) : v ∈ kernel target :=
  h v hv

end Kernels

end GlobalLightfieldTheory

