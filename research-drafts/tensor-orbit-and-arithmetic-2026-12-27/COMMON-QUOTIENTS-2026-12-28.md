# Common algebra quotients by three simultaneous ranks — 28 December 2026 UTC

**Jason Gray and Nick Etz — Eidetic Arithmetic.** Research draft with AI assistance. Independent specialist verification and literature priority review remain outstanding.

Read the [complete exact proof](tensor-forms/quotient-cuts.md) and [finite checker](tensor-forms/check_quotient_cuts.py). The [earlier corner comparison](tensor-forms/Tensor-Corners.tex) is already public and its edition is preserved, as are the Cartesian, Witnesses and Recovery manuscripts.

For two finite-dimensional unital associative algebras over an arbitrary field, normalize the ordered multiplication tensors and form the marked mixed tensor of the algebra and the opposite algebra. An output subspace passes when its stacked multiplication rank and both ranks on the two retained unit axes are all equal to its dimension. The accepted planes are in bijection with triples of two two-sided ideals and an isomorphism of the quotient algebras. Maximizing the accepted dimension recovers the largest common quotient dimension, and equality with both input dimensions detects isomorphism. Finite-field counts give a positive quotient pairing, not just the semisimple pairing. The number of scalar slices necessary for that test can be unbounded; for a square-zero radical of dimension d, exactly d slices suffice and are necessary in the stated variant.

**Scope:** The proof assumes unital ordered inputs, the retained axes and access to a common output subspace. It does not furnish an algorithm to search over arbitrary fields, reconstruct unrestricted nonunital tensors with independently based sites, or classify all tensors. No new Lean replay or independent priority claim is made.

**Finite diagnostic:** independently translated the supplied checker to exact binary arithmetic and reproduced 24 ordered algebra pairs and 4,791 output-plane tests, including noncommutative triangular inputs; all observed counts agreed with independently enumerated surjections. This is finite validation, not the universal proof.

## Provenance and exact exported sources

Math source checkpoint `4836a0bd8c5d3ce4abf49aa7256fa888f4ece010` (28 December 2026, 06:42:25 UTC). Original result commit `2d37ede027`. The exports below have unchanged source Git blob identities. Prior collection checksums and credit-edition tables continue to describe their original releases; this dated supplement gives the separate manifest for the new files.

| Original path | Git blob SHA |
| --- | --- |
| research/tensor-galois/tensor-forms/quotient-cuts.md | `6d32fe575bbe5466bcbe0c2ceb24f0d903bf2eb9` |
| research/tensor-galois/tensor-forms/check_quotient_cuts.py | `7499e8b362474daaa890e831a4391c4fbaab433e` |
