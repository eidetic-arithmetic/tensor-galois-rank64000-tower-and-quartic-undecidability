# Galois Theory for Tensor Extensions III — crossing ranks over number fields

**Research draft — 26 December 2026 UTC.** Jason Gray (developed with Astra 6.3, as credited). Part III, *Solving without division*, checkpoint `93153c7966a19da5cee468bf15b6d477367a5648`, 08:05:51 UTC. [Original PDF](Tensor-Galois-III.pdf) · [TeX](Tensor-Galois-III.tex) · [replay](checks.txt).

## New result in Section 13

Theorem 13.1 gives infinitely many formats in which the local least-common-multiple rank bound fails globally. For coprime odd squarefree $1<b<c$ with every prime of $c$ at most $b$, the paper constructs **some** number field, central division algebras of degrees $2b,2c$, and a rational tensor on the four simple spaces of opposite Brauer classes in order, with crossing ranks $r_{13}=bc$ and $r_{14}\le 3bc$. At $(b,c)=(7,15)$, dimensions $(14,14,30,30)$ give product at most 33,075 versus the proposed 44,100 lower bound. Both relevant Brauer sum and difference indices are $bc$.

The argument turns an additive dependence of three elements in a division algebra into a kernel for an ordered product, then a crossing rank loss. Moving unordered spectra allows local smoothness and patching via the cited Crawley-Boevey and Moret-Bailly results. The local theorem and common-witnessing-place consequence in Section 7 are unaltered. The ground field is allowed to change, and the exact global feasible region for prescribed classes remains open. The earlier period comparison assertion in Part III is separately conditional and not used in the new counterexample.

## Review material and tests

The [cited Part I source](dependencies/Tensor-Galois.tex) and [Part II source](dependencies/Tensor-Galois-II.tex), including the support-divisibility descent lemma used by Section 13, are supplied as exact source-only proof references from their cited checkpoint `4754d6c87f0ff90508105a454dbe5bcf367e665f`. That checkpoint has no individual Part I or Part II PDF. Earlier broad claims retain their original manuscript status and hypotheses.

Fresh exact Python runs, all with assertions enabled: [radical lift](check_radical_lift.py) (81 basis words, 2,401 tensor square tests, coefficient normalizations through degree 16), [mixed crossing](check_mixed_crossing.py) (81,000 arithmetic identities, 450 nonzero binary tensors), [crossing orders](check_crossing_orders.py) (nine multiplicity arrays, 192 split triples passed both flattening identities). These are finite checks of the identities and construction, not verification of the number-field existence argument or universal statements. No fresh PDF build, independent analytic audit or Lean certification is claimed. Exact originals and the new checks' output retained, with [source provenance](SOURCE-BLOBS.tsv) and [checksums](SHA256SUMS).
