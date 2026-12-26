# Tensor field degrees, orbits, spectra and divisibility — 26 December 2026

**Research drafts; not peer reviewed.** Source date: 26 December 2026. Exact source snapshot: Jason1649/Math commit `0266f41f8148e0b816d5b913bd5e220e95959f37` (source repository is private; source blob identities are supplied in SOURCE-BLOBS.tsv).

These dated research drafts extend the earlier [shared tensor forms collection](../shared-tensor-forms-2026-12-26/README.md), which is preserved in place.

- [All degrees of a tensor orbit](tensor-forms/Tensor-Orbits.pdf): from arbitrary arrays over a number field, algorithmically determine all successful field degrees as a finite union of positive finitely generated additive monoids, also for simultaneous basis changes and affine-group torsors. Connected stabilizers admit a field of the same degree as a successful étale algebra, with specified completions and full symmetric group.
- [Extension degrees](tensor-forms/Tensor-Degrees.pdf): trace multiplication tests every component field; supported cohomological data retain global obstructions invisible at completions. An order-two obstruction with gcd two can have arbitrarily large first successful degree.
- [Field degrees of trace tensors](tensor-forms/Tensor-Traces.pdf): five letters first exhibit nonadditive spectra; eight first exhibit gcd-one failure of descent. Includes finite group census and certificates.
- [Which degrees can occur?](tensor-forms/Tensor-Spectra.pdf): inverse characterization of successful degrees by finite unions of multiples with allowed finite deletions, plus simultaneous primitive and symmetric-degree classification; constructions with scalar centroid. Connected-stabilizer monoid classification and least dimensions remain open.
- [Divisibility inside a field tensor](tensor-forms/Tensor-Lattices.pdf): realize products of subspace lattices by one field trace tensor; five degree tests encode bounded integral systems.
- [Degree profiles of two fields](tensor-forms/Tensor-Filters.pdf): sharp 2^h h! count of divisibility minima in the stated abelian-complement family, partial matchings for faithful characters, and prescribed prime-exponent profiles after the required common substitution and scaling. The nonabelian-complement count remains open.
- [Whole shared indices and their prices](price-arithmetic/Whole-Prices.pdf): a sharp four-copy result at support size four and universality of bounded integral fibers at five sites.

The complete pinned tensor-forms folder and price-arithmetic companion are supplied so relative checker imports work. Earlier unchanged files are included with byte identity, while the original release remains separately accessible. Use the original Python scripts from their containing directories; the group census uses GAP and applicable group libraries. The finite implementations check examples, supported lattice calculations and arithmetic; they do not implement all field-existence proofs or establish the entire analytic/algebraic argument. Source-produced transcripts are retained; no fresh execution, fresh Lean replay, LaTeX rebuild, or independent full proof audit is asserted for this release. These are research drafts, not a claim of a new unconditional rational Hilbert's tenth theorem.

## Provenance and integrity

[Source blob manifest](SOURCE-BLOBS.tsv) · [SHA-256 checksums](SHA256SUMS). All original bytes were fetched from the pinned source and their Git blob identities reproduced in this public repository. Run `sha256sum -c SHA256SUMS` from this directory to check content integrity. The original sources retain their original citation links, authorship and dates.
