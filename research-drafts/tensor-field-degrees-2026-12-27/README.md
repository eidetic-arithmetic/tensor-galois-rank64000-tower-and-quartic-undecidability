# Tensor comparison, field degrees and local/global restrictions — research drafts (27 December 2026 UTC)

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

27 December 2026 UTC — attribution-only edition: the current PDF first pages and corresponding TeX author lines visibly carry both names, preserving earlier acknowledgments and the mathematical content. The PDFs add a publication credit line and metadata to the original rendered pages (not a fresh LaTeX build). [ATTRIBUTION-EDITION.tsv](ATTRIBUTION-EDITION.tsv) records the archived and new blob IDs; [SOURCE-BLOBS.tsv](SOURCE-BLOBS.tsv) continues to document the exact original provenance. The unchanged original edition is at [public commit `a2e891b67`](https://github.com/eidetic-arithmetic/tensor-galois-rank64000-tower-and-quartic-undecidability/tree/a2e891b673d927c7ec538560c42ded726d77037c/research-drafts/tensor-field-degrees-2026-12-27). The current checksums cover the credit-only edition.


These exact manuscripts continue the [26 December field-degree collection](../tensor-field-degrees-2026-12-26/README.md). They are review drafts, not a certified theorem release. Authors and original manuscript dates are preserved. Source snapshot: Jason Gray's Math main, 36426f0cbaee9494e1382649cd82dfae30f4f10d (27 December 2026, 02:42 UTC). SOURCE-BLOBS.tsv lists each exact source identity and path. The earlier public collection and [related tensor forms/divisors](../shared-tensor-forms-2026-12-26/README.md) supply previously published prerequisites; original citation URLs are kept for provenance.

## Degree and local/global classification
- [Exact stabilizers](tensor-forms/Tensor-Exact.pdf): full independent site stabilizer up to two scalars, including integral/fiberwise construction; uses a nonassociative simple unital algebra.
- [Local and global degree monoids](tensor-forms/Tensor-Hasse.pdf): simultaneous inverse test for a connected comparison; separate existential degree monoids from local success on an individual field. Degrees permitting Hasse failures are characterized.
- [Separation](tensor-forms/Tensor-Separation.pdf): degree 64 forced locally by 24, 30 and 88 in the stated model, with an explicit connected global monoid that omits it.
- [Tame local divisor test](tensor-forms/Tensor-Tame.pdf): prime-power gcd test, with dependence on residue and cyclotomic degrees; composite gcd remains a separate question.
- [First forced local discrepancy](tensor-forms/Tensor-First.pdf): sharp first degree 24, agreement through 23 for a locally determined enlargement of the same gcd; not a claim that every individual low-degree field satisfies Hasse.
- [Linear readings](tensor-forms/Tensor-Readings.pdf): common base local test, evaluation of matrices over Z/g on one vector, exact feasible vectors in each degree and restriction law in towers; every vector at sufficiently large multiples of g. [Reference arithmetic](reference-arithmetic/Reference-Arithmetic.pdf) is included as the cited companion.

## Geometric and arithmetic continuation
- [Limits](tensor-forms/Tensor-Limits.pdf) reflects orbit closures and local germs of bilinear products into three-site tensors; exact valuation-ring elementary divisor lists.
- [Order](tensor-forms/Tensor-Order.pdf) gives exponential first nonzero polynomial order for zero-one tensors in stated families, with cusp and approximation degree lower bounds.
- [Cancellation](tensor-forms/Tensor-Cancellation.pdf) develops five-site/conditional word tests and compatibility of labels, with actual hypotheses in each theorem; not unrestricted arbitrary arity.
- [Paths](tensor-forms/Tensor-Paths.pdf), [Implications](tensor-forms/Tensor-Implications.pdf), and [Kernels](tensor-forms/Tensor-Kernels.pdf) give arithmetic class checks, linear systems and explicit packet witnesses. Bounds in terms of a detecting field do not bound that field degree or internal block sizes.

## Verification
Exact PDFs, TeX inputs, original finite examples, programs and recorded transcripts are included. Earlier unchanged proof manuscripts remain at the preceding public release. Run the source checkers in `tensor-forms/` with Python (some require SymPy and Z3), or the separate GAP census with GAP. Source transcripts are the authors' reported checks; this publication verifies Git identities and SHA256, not a fresh proof audit, Lean kernel check, LaTeX rebuild or universal finite-case replay. No private book-only or unrelated research has been included.
