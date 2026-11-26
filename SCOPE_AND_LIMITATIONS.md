# Scope and limitations

## What the machine-checked core says

The Lean library proves algebraic statements about abstract types and linear maps:

- A constant response embeds into the chosen general BSDF interface.
- For a ring element `K`, the finite sum identity is
  `(1 - K) * (∑ i ∈ range n, K ^ i) = 1 - K ^ n`.
- If `K ^ n = 0`, the finite sum is a left inverse of `1 - K` in the stated commutative ring.
- For linear observation and target maps, kernel inclusion is equivalent to target constancy on observation fibers.
- The kernel of a paired observation equals the intersection of the component kernels.
- An added channel removes a particular old-dark direction when that added channel is nonzero on it.
- A two-dimensional counterexample proves that this partial gain alone need not imply target identifiability.

These statements are checked by Lean only when a build succeeds for the pinned toolchain and dependency revision.

## What remains a contract or is not formalized

The following are outside the current proofs:

- The physical interpretation of the abstract carriers as a particular `Ω × S²` function space.
- A correct Maxwell, BSDF, interface, phase-function, polarization, or receiver implementation.
- Boundedness, spectral-gap, or convergence hypotheses for the infinite-dimensional transport resolvent.
- Equivalence between a linearized kernel condition and global nonlinear recovery without additional hypotheses.
- The physical Lambertian law `f_r = ρ/π`; the Lean constructor only models constant outgoing response.
- A Maxwell-to-geometric-optics bridge, its error bounds, or universal finite-view stable recovery.
- Empirical validation, real-material measurements, independent ground truth, or official scoring.

No theorem in this repository should be read as proving those obligations. In particular, an abstract `TransportModel` is an interface, and a status value of `notFormalized` is an explicit non-claim.
