# References after tensor closure

> **Superseded by the [sharp rational weight edition](../closed-systems-sharp-2026-12-26/README.md)** (26 December 2026, 07:53 UTC). The new flag witness settles the previously open unrestricted even-dimensional case, with sharp weight $n-1$. This earlier dated source is preserved unchanged.

**Research draft — 26 December 2026 UTC.** Jason Gray (assisted by OpenAI Astra, as credited in the paper). Exact [TeX source](Closed-References.tex), original source snapshot `191b2824f37144f0df3b63ff707944ffa0c1eb50`. The source was first committed at 06:28:33 UTC and extended at 06:30:35, 06:37:43 and 06:41:14 UTC.

This is a companion to [Tensor Galois VII](../Tensor-Galois-VII.pdf). Its cited Part VII [TeX](../Tensor-Galois-VII.tex) matches the stated source revision byte for byte; the present manuscript changes the experiment to operation spaces closed under tensor products, permutations and contractions, rather than the arbitrary-subspace model of Part VII's earlier rank-allocation results.

## Statement map (as claimed by the draft)

- **Theorem 1.1:** for dimension n ≥ 3, combined budget w = b + 2∑ min(n,hᵢ) ≥ n−1 is sufficient over the rationals and sharp for odd dimensions. The stated characteristic-zero sufficiency uses w ≥ n; dimensions one and two are treated separately. Section 5 treats dimension four and positive forms in higher even dimensions.
- **Section 6:** for even n ≥ 6, the manuscript gives the sharp threshold w = n−2 when the pointwise stabilizer of one side is reductive, including the nonsplit/disconnected cases treated there. Section 7 establishes the same sufficient budget if the Lie algebra of K (the scalar extension of the pointwise stabilizer H) has no geometric rank-one nilpotent. The unrestricted even-dimensional n−2 assertion is **not** established: the remaining exceptional case must have both a nontrivial unipotent radical and a geometric rank-one nilpotent. These are statements about all price-one query bits and rational conjugacy in the specified closed model.
- **Section 8:** for rational-base inputs presented by bases (or a fixed computable laboratory), the rank-one bit for one anonymous tensor operation is many-one equivalent to rational polynomial feasibility even in the structural two-dimensional laboratory with a symmetric affine pencil, or a two-by-two quartic output of promised price one or two. Minimum positive rank is Turing equivalent. This is a reduction to rational H10, not a proof that rational H10 is decidable or undecidable. The contrast for a variable on a single known operation line is elementary decidability.

## Verification boundary

This is the original source-only manuscript: no corresponding PDF or dedicated computational checker accompanied this source checkpoint. The source blob and SHA-256 digest have been checked; the cited Part VII source identity is matched to the existing public package. No new LaTeX build, independent analytic/group-theoretic audit, Lean formalization or full proof replay is claimed. The prior Part VII finite checks do not certify these new results. Original Part VII and the main paper remain unchanged.

[Source provenance](SOURCE-BLOBS.tsv) · [Checksums](SHA256SUMS)
