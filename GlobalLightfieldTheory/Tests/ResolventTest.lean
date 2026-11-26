import GlobalLightfieldTheory.Resolvent

open GlobalLightfieldTheory

example (K : ℚ) (h : K ^ 3 = 0) :
    (1 - K) * (∑ i ∈ Finset.range 3, K ^ i) = 1 :=
  finite_geometric_inverse K 3 h
