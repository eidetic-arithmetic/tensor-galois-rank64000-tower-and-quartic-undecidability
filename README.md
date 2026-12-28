# Tensor Galois Theory: The Common-Multiplier Erasure Tower Through Rank 64,000, All-Rank Solvable & PSL₂(q) Exclusion, Bare Associative-Table Action Recovery Through 9 Letters, and Single-Ray Quartic DPRM Undecidability

**Eidetic Arithmetic research programme — Jason Gray and Nick Etz.** The 27 December 2026 UTC research-draft collections carry a credit-only publication edition; see each collection’s `ATTRIBUTION-EDITION.tsv` and archived original provenance.


> **Correction notice (23 December 2026):** Theorem 1.5(i) requires positivity on a transverse complement of the ray within the Hessian kernel, not on the entire kernel. Theorem 1.5(ii)(c) quantifies over arbitrary pairs of small transverse errors, not just split components. Read the [erratum and exact checks](ERRATA.md) alongside the original dated manuscript.

This release packages the self-contained paper *Tensor Galois Theory: The Common-Multiplier Erasure Tower Through Rank 64,000, All-Rank Solvable & $\mathrm{PSL}_2(q)$ Exclusion, Bare Associative-Table Action Recovery Through 9 Letters, and Single-Ray Quartic DPRM Undecidability* together with its standalone Lean 4.36.0 + Mathlib v4.36.0 formalization (`TensorGalois`, 60 audited declarations, zero `sorry`, zero `native_decide`, and zero custom axioms).

## Headline Results

### Pillar 1: Common-Multiplier Erasure Tower and Finite Flat Torsors
- **Theorem 1.1 (Exact Odd-Torsor Equivalence — unconditional):** For finite free commutative $\mathbb{Z}$-orders $A, B$ with étale generic fibres, the minimal rank $e(A, B)$ of a nonzero order $C$ with $A \otimes_{\mathbb{Z}} C \simeq B \otimes_{\mathbb{Z}} C$ obeys a universal $2$-power cyclotomic tower ($T_q = \mathbb{Z}[\zeta_{2q}]$, $q = 2^a$, ultrametric $\log_2 e$, joint maximum $\max_i e(A_i, B_i)$, and odd-degree descent) if and only if $H^1_{\mathrm{fppf}}(\mathbb{Z}, F) = 0$ for every simple nonzero commutative finite flat group scheme $F$ over $\mathbb{Z}$ killed by an odd prime $p$.
- **Theorem 1.2 (Unrestricted Rank $64{,}000$ Tower — conditional on OpenAI's ERH for Dedekind zeta functions):** Combining Dembélé--Schoof ($p \le 37$) with OpenAI's December 11, 2026 extended Riemann hypothesis for Dedekind zeta functions, Raynaud's tame-inertia interval $[0, 1/(p-1)]$, projective-line pencil counting, and Lagrange interpolation, the universal cyclotomic tower and joint-maximum rule hold for all pairs of orders of common rank $n \le 64{,}000$ with no assumption on their splitting fields.
- **Theorem 1.3 (All-Rank Solvable, Alternating, Sporadic, and $\mathrm{PSL}_2(q)$ Exclusion — conditional on OpenAI's ERH):** Any hypothetical exceptional simple finite flat module $V$ over $\mathbb{Z}$ of odd prime exponent $p$ with $\dim_{\mathbb{F}_p} V > 1$ requires $p \ge 41$ and an almost-simple projective Galois image $J$ whose simple socle $S$ (of order divisible by $p$) is of Lie type and not isomorphic to $\mathrm{PSL}_2(q)$ in either defining or cross characteristic. In defining characteristic, every absolutely irreducible constituent restricts to a single Frobenius twist of a minuscule module and satisfies $H^1(H, V) = 0$. Consequently, the universal tower holds in every rank for all splitting groups with no Lie-type composition factor outside $\{\mathrm{PSL}_2(q)\}$.

### Pillar 2: Bare Associative-Table Recovery of Finite Group Actions (Unconditional)
- **Theorem 1.4(i) (Nine Letters and Frattini Bound):** For every finite group $G$, the bare subgroup counts $s_H(X)$ of $H$-equivariant associative binary operations uniquely determine every nonempty $G$-set $X$ of cardinality $|X| \le 9$ up to equivariant bijection. In arbitrary degree, any minimal subgroup $H$ where two actions with identical associative marks differ in fixed points by $t > 0$ satisfies $|Y| \ge t \cdot |\mathrm{Max}(H)|$ with virtual difference inflated from $H/\Phi(H)$.
- **Theorem 1.4(ii) (Prime Planes):** For every prime $p$ and $E = \mathbb{F}_p^2$, comparing $X = E \sqcup p \cdot \mathrm{pt}$ against the disjoint union $Y$ of the $p + 1$ line quotients gives $X|_L \simeq Y|_L$ on every proper subgroup $L < E$, yet strictly $s_E(X) > s_E(Y)$.
- **Theorem 1.4(iii) (Sign Reversal and All-Degree Nilpotent Recovery):** Adjoining an unbalanced common summand $W$ can reverse the inequality ($s_E(k(X+W)) < s_E(k(Y+W))$ for large $k$ at $p = 2$), yet observing $s_H(X+W)$ across subgroups $H \le G$ and known common additions $W$ uniquely reconstructs every finite nilpotent group action $X$ in arbitrary degree via the nonvanishing subspace-lattice Möbius number $(-1)^e p^{\binom{e}{2}}$.

### Pillar 3: Single-Ray Sum-of-Squares Quartic DPRM Undecidability and Residual Criterion
- **Theorem 1.5(i) (Unconditional DPRM Undecidability at Budget $1$):** There is no algorithm deciding emptiness, finiteness, $\Omega(\sqrt{H})$ growth, positive logarithmic lower density, or existence of an eventual finite invertible rational affine descent menu for the budget-$1$ integer sublevel $\{F_a \le 1\}$ in an explicit family of globally sum-of-squares integral quartics with a single fixed irrational interior zero ray ($x = \sqrt{2}\,y$), fixed rank-$2$ Hessian, fixed derivatives through order $3$, and fixed full Hessian-kernel restriction that is positive definite on a transverse complement of the ray, varying only two coefficients ($h^3 z_0$ and $h^4$).
- **Theorem 1.5(ii) (Completed-Square Residual Criterion):** Completing the square $Q(v) + L(v, w, w) + R(w) = Q(v - B(w, w)) + J(w)$ at the zero ray yields an exact dividing line: $J(w) > 0$ off $0$ is equivalent to uniformly bounded transverse distance and to the local addition test on **all** sufficiently small pairs of transverse errors $e_1,e_2$: $F(u+e_1+e_2)\le C(F(u+e_1)+F(u+e_2))$, yielding full decidability (under OpenAI's effective Vojta and Schanuel theorems), whereas $J(w_0) = 0$ ($w_0 \ne 0$) forces curved real escape at the sharp exponent $T^{1/3}$.

## Paper and Formalization

- **Paper:** [`papers/tensor-galois-rank64000-tower-and-quartic-undecidability/Tensor-Galois-Rank64000-Tower-and-Quartic-Undecidability.pdf`](papers/tensor-galois-rank64000-tower-and-quartic-undecidability/Tensor-Galois-Rank64000-Tower-and-Quartic-Undecidability.pdf) (source `.tex` alongside it)
- **Claim-by-claim proof audit:** [`papers/tensor-galois-rank64000-tower-and-quartic-undecidability/PROOF-AUDIT.md`](papers/tensor-galois-rank64000-tower-and-quartic-undecidability/PROOF-AUDIT.md)
- **Lean 4.36.0 library:** [`Lean/TensorGalois.lean`](Lean/TensorGalois.lean) re-exporting [`Lean/TensorGaloisTowerAndQuartic.lean`](Lean/TensorGaloisTowerAndQuartic.lean) (53 declarations) and [`Lean/QuarticDPRMUnconditional.lean`](Lean/QuarticDPRMUnconditional.lean) (7 unconditional DPRM declarations, built on the bundled universal Diophantine library [`Lean/ArithRenorm/BookSpine/DPRM/`](Lean/ArithRenorm/BookSpine/DPRM/) adapted from Cameron Freer's Lean 4 formalization under Apache License 2.0).

### Formalization Scope (Lean vs. Prose)

All **60 audited declarations** in [`Lean/Audit.lean`](Lean/Audit.lean) compile cleanly and depend solely on `[propext, Classical.choice, Quot.sound]` (recorded in [`Lean/AXIOM-AUDIT.txt`](Lean/AXIOM-AUDIT.txt)):

- **51 unconditional Lean theorems:** **unconditional budget-$1$ feasibility and infinitude parts of Theorem 1.5(i)** (`single_ray_quartic_budget_one_undecidable_unconditional` and `single_ray_quartic_infinitude_undecidable_unconditional`, proved with zero DPRM hypothesis from the bundled universal Diophantine polynomial, exact degree-2 homogenization, Lagrange's `Nat.sum_four_squares`, and Mathlib's `ComputablePred.halting_problem`); $\mathbb{F}_p$-affine averaging; non-abelian $1$-cocycle lifting along normal series; Jordan unitary commutator contraction; pencil union counting; affine torsor dichotomy; two-idempotents centrality; all Raynaud, rank-$33{,}619$, rank-$64{,}000$, minuscule, and $\mathrm{PSL}_2(q)$ numerical and cyclotomic gcd bounds (`psl2_field_twist_gcd_eq`); concrete non-solvability of $A_5$; zero-square semigroup injectivity and the exact prime-plane $p^{p^2}$ cardinality lower bound (`prime_plane_X_zero_square_card_lower_bound`); the complete prime-order projection theorem (Lemma 4.2); cross-orbit prohibition; the $p \ge 5$ prime-plane inequality; maximal-subgroup letter bound; explicit subspace-Möbius nonvanishing; entropy bracket separation; the $p = 2$ sign-reversal entropy derivative bound (`sign_reversal_entropy_derivative_neg`); and the sum-of-squares quartic zero-ray, budget-$1$ Diophantine equivalence, $\Omega(\sqrt{H})$ slack family, Pell irrationality, and completed-square / $T^{1/3}$ escape and sharpness ingredients. These are specific formal statements, not full formal undecidability of all listed predicates or a proof of the geometric class and general criterion; see [erratum](ERRATA.md).
- **8 bridge- or hypothesis-conditioned Lean formalizations:** `ultrametric_price_from_tower`, `joint_payment_max_from_tower`, and `odd_degree_descent_from_tower` (over `CyclotomicTowerSystem`); `tower_iff_odd_prime_torsor_vanishing` (over `OddTorsorTowerBridge`); `solvable_group_tower_all_ranks` (over `SplittingGroupTowerFramework`); `prime_plane_strict_separation_all_primes` (combining the unconditional $p \ge 5$ bound with the combinatorial upper bound on $Y$ and the $p = 2, 3$ counts as hypotheses); `nilpotent_action_recovery_with_additions` (subgroup-size induction taking minimal-discrepancy separation as a hypothesis); and the generic reduction wrapper `single_ray_quartic_budget_one_undecidable` (discharged unconditionally in `QuarticDPRMUnconditional.lean`). The arithmetic-geometry, group-cohomology, and classification inputs (Dembélé--Schoof, Abrashkin--Fontaine, OpenAI ERH/Vojta/Schanuel, Raynaud, Steinberg, Khare--Wintenberger, Dickson, and Burnside/entropy asymptotics) are proved or cited in prose.
- **1 tabulated-input arithmetic check:** `sporadic_class_count_exclusion` verifies all 14 strict totient inequalities against the ATLAS-tabulated conjugacy-class counts of $J_4$, $\mathrm{Ly}$, $\mathrm{B}$, and $\mathrm{M}$ (Table 1).

## Verification

From a clean clone of this repository:

```bash
bash scripts/verify.sh
```

Inside the parent research repository (reusing the shared Mathlib cache):

```bash
bash scripts/verify.sh --shared-packages ../../tools/lean/.lake/packages
```

## Open Work and TODOs

### Open Mathematical Problems
1. **Unrestricted tower beyond rank $64{,}000$ and prime $p \ge 41$:** Eliminate remaining simple groups of Lie type outside $\{\mathrm{PSL}_2(q)\}$ as projective socles of simple commutative finite flat group schemes over $\mathbb{Z}$ of odd prime exponent $p \ge 41$ (both in defining characteristic, where minuscule rigidity leaves only the translation torsor $V \rtimes H$, and in cross characteristic), or sharpen the projective-line pencil cutoff beyond $64{,}000$.
2. **Bare associative-table recovery at $\ge 10$ letters:** Determine whether bare subgroup marks $\{s_H(X) : H \le G\}$ (without common additions) still recover every finite $G$-set $X$ of cardinality $|X| \ge 10$, or whether a counterexample exists (for instance at degree $10$ with a perfect minimal discrepancy or at degree $12$ with $H/\Phi(H) \simeq C_3^2$).
3. **Non-nilpotent recovery with common additions:** Extend Theorem 1.4(iii) beyond finite nilpotent groups by characterizing which non-nilpotent finite groups $H$ satisfy $D_N = \frac{1}{|H|}\sum_{J \le N} |J|\mu(J, H) \ne 0$ for some proper normal subgroup $N \trianglelefteq H$.
4. **Lattice vs. real curved escape between $T^{1/3}$ and $\sqrt{T}$:** Determine whether integral quartics with vanishing completed-square residual can exhibit undecidable or infinite lattice families at transverse scales strictly between $O(1)$ and $\Theta(\sqrt{T})$.

### Formalization and Release TODOs
1. **Small-prime ($p = 2, 3$) prime-plane certificates and $s_E(Y)$ upper bound in Lean:** Formally verify the exact $p = 2$ ($454 > 98$) and $p = 3$ ($118{,}120 > 1{,}882$) counts and the combinatorial upper bound on $s_E(Y)$ inside Lean to make `prime_plane_strict_separation_all_primes` fully unconditional.
2. **Full affine-descent nonexistence in Lean:** Formalize the subsequence and convergence argument of Theorem 1.5(i) Step 4 on top of `pell_power_inv_irrational`.
3. **Standalone clean-clone CI dry run and release tagging:** Run `prepare-release.py` to export a clean clone outside the parent repository, verify `bash scripts/verify.sh` end-to-end, confirm author line and credit conventions, and tag `v1.0` with a Zenodo DOI.

## Licensing and Credit

- Code and Lean formalizations written for this release are licensed under the [MIT License](LICENSE).
- The bundled universal Diophantine library under [`Lean/ArithRenorm/BookSpine/DPRM/`](Lean/ArithRenorm/BookSpine/DPRM/) is adapted from Cameron Freer's [Hilbert's tenth problem in Lean](https://github.com/cameronfreer/hilbert10) and remains under the Apache License 2.0 (preserved in [`Lean/ArithRenorm/BookSpine/DPRM/LICENSE`](Lean/ArithRenorm/BookSpine/DPRM/LICENSE) and [`Lean/ArithRenorm/BookSpine/DPRM/PROVENANCE.md`](Lean/ArithRenorm/BookSpine/DPRM/PROVENANCE.md)).
- The paper PDF and LaTeX manuscript are licensed under CC BY 4.0.

Assisted by OpenAI Astra and Anthropic Claude.

---

Part of the `eidetic-arithmetic` release series.

## Additional research drafts (23 December 2026)

- [Ternary quartic budget decisions](research-drafts/ternary-quartic-budget/README.md): three-variable classification, exact example checks and scope of the effective argument.
- [Odd-order asymptotic tensor rank](research-drafts/odd-order-asymptotic-tensor-rank/README.md): the original December 13 research manuscripts, with explicit notice of the stronger public December 22 exact formula.

## Related research draft — December 2026

[What Does an Obstruction Tell You to Invent?](research-drafts/obstruction-to-operation/README.md): original working manuscript and exact example-check artifacts, preserved separately for review. See the draft guide for scope, arithmetic assumptions, and verification boundaries.

- [Obstruction to Operation, December 26 continuation](research-drafts/obstruction-to-operation/continuation-2026-12-26/README.md): below-square-root quartic descent, minimum hidden-readout and menu classifications, and adaptive encodings; exact manuscript and fresh finite replay.

## Additional dated drafts — 26 December 2026

- [Square-root boundary for quartic descent](research-drafts/obstruction-to-operation/square-root-boundary-2026-12-26/README.md): dated research manuscript, exact source and checker material with explicit verification scope.

- [Rational reference budgets and possible methods](research-drafts/rational-reference-budgets/README.md): dated research manuscript, exact source and checker material with explicit verification scope.
- [References after tensor closure — sharp rational weight](research-drafts/rational-reference-budgets/closed-systems-sharp-2026-12-26/README.md): expanded dated companion with the sharp all-allocation rational threshold for closed tensor systems, a flag witness, and anonymous operation feasibility reductions. [Earlier source-only edition](research-drafts/rational-reference-budgets/closed-systems-2026-12-26/README.md) retained.
- [Tensor Galois III — crossing ranks over number fields](research-drafts/crossing-ranks-number-fields-2026-12-26/README.md): new Section 13 counterexamples to a uniform global crossing-rank bound, exact manuscript, cited proof sources and finite replay; the exact global feasible region remains open.

- [Tensor forms, divisors, genus, localization, powers and action (26 December 2026)](research-drafts/shared-tensor-forms-2026-12-26/README.md): dated research drafts, exact sources and finite-check material, with verification boundaries preserved.

- [Tensor field degrees, orbits, spectra and divisibility — 26 December 2026](research-drafts/tensor-field-degrees-2026-12-26/README.md): exact original sources, checker materials and scope notes.

## Public research-draft continuation — 27 December 2026 UTC

- [Compatible tensor cancellation, connected degree forcing, and norm-tensor witness realization](research-drafts/tensor-field-degrees-2026-12-26/README.md#27-december-2026-utc--compatible-cancellation-and-forced-degrees): four new manuscripts, exact source components and source checkers; conditions and open ancestry/class cases stated in the guide.

- [Tensor comparisons: local/global degree monoids, linear readings and limits (27 December 2026)](research-drafts/tensor-field-degrees-2026-12-27/README.md): exact dated source and finite-check material, including sharp first local discrepancy and arithmetic cancellation extensions.

- [Tensor origin of arithmetic and orbit geometry (27 December 2026)](research-drafts/tensor-orbit-and-arithmetic-2026-12-27/README.md): sharp connected Hasse-format result, arithmetic interpretation, interpolation and permutation-symmetric tensor rank, exact dated source and verification scope.

- [Connected tensor formats and simultaneous word transport — 27 December 2026](research-drafts/connected-formats-and-word-transport-2026-12-27/README.md): sharp concise exchange formats (4,5,6), (4,4,8), two-register Hasse arithmetic and simultaneous word comparison/cancellation drafts.

- [Five-site Hasse menus and tensor pattern comparisons — 27 December 2026](research-drafts/tensor-five-site-and-patterns-2026-12-27/README.md): quartic norm menu classification and ternary decision tests, with stated hypotheses and exact check scope.

- [Sharp side-seven swaps and the one-six-site Hasse test](research-drafts/tensor-five-site-and-patterns-2026-12-27/side-seven-and-six-site/README.md): distinct sharp maxima for swaps and dihedral kernels; exact authored draft and fresh finite replays.
- [Cancellation kernels and profiles](research-drafts/tensor-five-site-and-patterns-2026-12-27/cancellation-kernels-and-profiles/README.md): conditional decision criteria, exact source and credit provenance.
- [Exact minimal and jointly concise local-global tensor-swap formats (27 December manuscripts)](research-drafts/tensor-five-site-and-patterns-2026-12-27/minimal-swap-formats-2026-12-28/README.md): claimed exact ambient and jointly concise classification with connected joint stabilizer, rational witnesses and fresh finite coverage/rank checks; individual and distinct-entry action boundaries stated.
- [Individual tensor swaps and castling (27 December manuscript)](research-drafts/tensor-five-site-and-patterns-2026-12-27/individual-swaps-castling-2026-12-28/README.md): proposed exact reduced-format classification for individually concise pairs with identical connected full stabilizers, constructive castling acceptance, exact test through largest side 5806, and explicit 6 × 8 × 10 arrays; the unrestricted later-loss converse remains open.


- [Common algebra quotients by three simultaneous ranks (28 December 2026)](research-drafts/tensor-orbit-and-arithmetic-2026-12-27/COMMON-QUOTIENTS-2026-12-28.md): exact common-quotient characterization for ordered unital tensors with a common output subspace and retained axes; maximal accepted rank detects algebra isomorphism, and finite-field counts compare nonsemisimple quotients. Includes proof and independently reproduced finite binary diagnostics; no arbitrary-field search algorithm claimed.

## Unmarked tensor cancellation and enriched algebra comparison — 28 December 2026 UTC

[Research-draft guide, exact source and verification scope](research-drafts/tensor-orbit-and-arithmetic-2026-12-27/unmarked-cancellation-2026-12-28/README.md). Earlier editions are preserved; no external referee or new kernel certification is implied.

## Research draft updates — December 28, 2026

- [Deletion covers and mixed differences](research-drafts/tensor-orbit-and-arithmetic-2026-12-27/deletion-covers-2026-12-28/README.md)
