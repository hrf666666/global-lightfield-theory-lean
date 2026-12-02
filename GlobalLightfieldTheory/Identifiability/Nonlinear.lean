module
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Tactic.SplitIfs
@[expose] public section
namespace GlobalLightfieldTheory

/-- Exact global target constancy on observation fibers, without linearity. -/
def FiberConstant {Θ Y Z : Type*} (F : Θ → Y) (P : Θ → Z) : Prop :=
  ∀ x y, F x = F y → P x = P y

/-- Select a representative on the observed range; default elsewhere. -/
noncomputable def fiberDecoder {Θ Y Z : Type*} [Inhabited Z]
    (F : Θ → Y) (P : Θ → Z) (y : Y) : Z := by
  classical
  exact if h : ∃ x, F x = y then P (Classical.choose h) else default

theorem fiberDecoder_apply {Θ Y Z : Type*} [Inhabited Z]
    (F : Θ → Y) (P : Θ → Z) (h : FiberConstant F P) (x : Θ) :
    fiberDecoder F P (F x) = P x := by
  classical
  unfold fiberDecoder
  split_ifs with hx
  · exact h _ _ (Classical.choose_spec hx)
  · exact False.elim (hx ⟨x, rfl⟩)

/-- UT10 in both directions for arbitrary nonlinear functions. -/
theorem fiberConstant_iff_decoder {Θ Y Z : Type*} [Inhabited Z]
    (F : Θ → Y) (P : Θ → Z) :
    FiberConstant F P ↔ ∃ D : Y → Z, ∀ x, D (F x) = P x := by
  constructor
  · intro h
    exact ⟨fiberDecoder F P, fiberDecoder_apply F P h⟩
  · rintro ⟨D, hD⟩ x y hxy
    rw [← hD x, ← hD y, hxy]

theorem decoder_stable_on_range {Θ Y Z : Type*} [PseudoMetricSpace Y]
    [MetricSpace Z] [Inhabited Z] (F : Θ → Y) (P : Θ → Z) (C : ℝ)
    (h : FiberConstant F P)
    (hstable : ∀ x y, dist (P x) (P y) ≤ C * dist (F x) (F y))
    {a b : Y} (ha : a ∈ Set.range F) (hb : b ∈ Set.range F) :
    dist (fiberDecoder F P a) (fiberDecoder F P b) ≤ C * dist a b := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  simpa only [fiberDecoder_apply F P h] using hstable x y
end GlobalLightfieldTheory
