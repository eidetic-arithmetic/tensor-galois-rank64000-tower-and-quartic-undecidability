# References after tensor closure — sharp rational weight

**Research draft — 26 December 2026 UTC.** Jason Gray (assisted by OpenAI Astra, as credited in the paper). This is the expanded edition first completed at 07:53:02 UTC, source checkpoint `0f9bc21051dae517c86b1ddfc7fc8fe0d11ad31b`. Original [PDF](Closed-References.pdf) · [TeX](Closed-References.tex) · [finite checker](check_closed_references.py) · [fresh replay](checks.txt).

The [earlier source-only version](../closed-systems-2026-12-26/README.md) is preserved. This companion concerns closed operation spaces on one rational vector space (containing structural operations, closed under tensor product, permutation and contraction), not the earlier arbitrary-subspace experiment. Its cited [Tensor Galois VII](../Tensor-Galois-VII.tex) matches the pinned revision of Part VII byte for byte.

## Result map (claims of the manuscript)

- **Theorems 1.1 and 11.1:** for $n\ge 3$ the combined reference weight $w=b+2\sum_i\min(n,h_i)$ has exact universal threshold $n-1$ over $\mathbb Q$, for every allocation. The new flag witness gives a single pair of closed systems inequivalent over the ground field whose bits all agree below that threshold. Its nontrivial unipotent radical explains the difference from reductive stabilizers. It closes the previously unresolved unrestricted even-dimensional threshold by showing that $n-2$ is **not sufficient**. The threshold is two in dimension two and zero in dimension one.
- For reductive pointwise groups in even dimension $n\ge6$, the sharp weight remains $n-2$; this includes the disconnected and nonsplit cases in the stated model. A single map in the unrestricted rational model costs rank $\lfloor n/2\rfloor$ ($n\ge 2$); e.g. seven in dimension fifteen.
- Section 9 distinguishes the rational result from a field-uniform one: over the constructed ordered characteristic-zero field the full weight $n$ can be necessary in even dimension even for positive forms.
- Section 10 gives the many-one equivalence of the rank-one bit of one anonymous operation with rational polynomial feasibility, under the explicit presentation convention, and Turing equivalence of the minimum positive rank. This does **not** decide rational Hilbert's tenth problem.
- Minimizing the maximum generator order of a pair witnessing the sharp threshold remains open.

## Verification

Exact source, PDF and checker are preserved. Fresh Python replay with assertions enabled passed 204,788 flag/list configurations, pairing and two-column rank checks, 13,500 local scaling identities and 8,568 finite pivot pairs. These are checks of identities and finite constructions, not a proof of the universal claims or an independent group-theoretic audit. No fresh LaTeX build, Lean verification or peer review is claimed. The original Part VII and main paper are unchanged. See [provenance](SOURCE-BLOBS.tsv) and [checksums](SHA256SUMS).
