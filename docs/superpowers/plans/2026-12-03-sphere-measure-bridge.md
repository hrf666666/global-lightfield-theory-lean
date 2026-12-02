# Canonical sphere measure bridge

This extends the already-authorized physical Lambertian formalization; it does not narrow the full goal.

## Required proof chain

- [x] Construct the disk-to-upper-sphere graph and inverse projection, proving unit norm, positive height and both inverse identities.
- [x] Prove the graph is a homeomorphism.
- [x] Construct the radial graph cone and prove injectivity and its upper-unit-ball image.
- [x] Derive its actual Fréchet derivative and determinant r²/z.
- [x] Apply Mathlib's Jacobian change-of-measure theorem to measurable chart subsets.
- [x] Prove the Euclidean coordinate split preserves the existing volume.
- [x] Compute the radial moment 1/3 and factor the cone integral.
- [x] Derive the 1/z density of canonical upper-sphere area in disk coordinates from Measure.toSphere.
- [x] Prove that cosine weighting cancels this density and gives the disk area measure.
- [x] Prove Lambertian normalization directly on canonical S² cosine-weighted solid angle.
- [x] Run the complete library/examples/critical-axiom build and bind full source SHA-256.
- [x] Commit the verified extension and publish through the authorized normal Git route when its network path is available.

The general-scene Maxwell gap, actual GO/WKB residual and stable-inverse bounds, authorized material/GT validation, and publishing status remain part of the original goal. A useful next mathematical step is to derive a lossy Maxwell energy bound from constitutive loss and a justified Green identity, rather than leave the final inverse constant as an unexplained input.

Verified public source commit: `53e5515ef04178de3478b2f8e6ad9ba8760d1604`. Public main and Git tree were independently compared to the delivered checkout.
