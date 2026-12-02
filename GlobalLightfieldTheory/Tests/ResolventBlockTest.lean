module
public import GlobalLightfieldTheory.Analysis.Resolvent
@[expose] public section
open GlobalLightfieldTheory
example {A : Type*} [NormedRing A] [CompleteSpace A] (K : A) (r : ℕ)
    (h : ‖K ^ r‖ < 1) :
    (1 - K) * blockResolvent K r = 1 := blockResolvent_left K r h
example {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (K : X →L[ℝ] X) (r : ℕ) (h : ‖K ^ r‖ < 1) (s : X) :
    ∃! u, u - K u = s := transport_exists_unique K r h s
