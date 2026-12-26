# What Does an Obstruction Tell You to Invent? — continuation

**Research draft — Jason Gray, assisted by OpenAI Astra.** Original manuscript dated December 15, 2026; the earlier public 68-page draft is [preserved here](../README.md). New original research checkpoints on December 26, 2026 UTC:
* [00:00:36 — one-direction quartic and affine descent](https://github.com/Jason1649/Math/commit/e4b15f5c127de43266d8d742e3480e011e642e43)
* [00:11:57 — hidden observations, polynomial menus, sharp quartic obstruction](https://github.com/Jason1649/Math/commit/8b85270598763353f7ffc2516c6fc599a6a93dc1)
* [00:24:41 — adaptive encodings and polynomial decoding](https://github.com/Jason1649/Math/commit/508affe1f7c5e76c6f3178ea9549a4a9a5356216)

Public draft release: **2026-12-26 UTC**. Source snapshot [5d4b23dea4b188169d942820a78c306b69c1e422](https://github.com/Jason1649/Math/tree/5d4b23dea4b188169d942820a78c306b69c1e422/research/tensor-galois/obstruction-to-operation). [PDF](Obstruction-to-Operation.pdf) · [TeX](Obstruction-to-Operation.tex) · [Finite checks](check.py) · [Recorded results](checks.txt).

The new investigations develop:
* §§46–49: a finite affine descent for a specified nonnegative homogeneous quartic on a pointed rational cone with a single irrational interior zero ray and one extra transverse Hessian null direction, below square-root width, subject to the stated lattice/regularity and arithmetic-input hypotheses. Two conjugate places at infinity lead to Laurent parametrizations, finite phase descriptions and exact menu tests.
* §§50–52: sharp additional-register and operation-menu classifications for the specified two-place curves; a four-variable quartic example rules out all polynomial readouts for a reversible affine enlargement while one integral rational reading suffices.
* §§53–55: adaptive invertible affine descents with arbitrary encodings on the stated two-place curves; exact minimum excess dimension, tests for bounded or finite extra registers in the one-update model, and sharp signed-additive-basis budget for polynomial decoding. For consecutive positive powers the order is N^(1/b) at fixed decoder degree b. The full tradeoff between register budget and menu size, approximation/bit complexity, and unrestricted polynomial search remain open.

The positive arithmetic algorithms use cited effective Vojta/Subspace estimates and other explicitly specified arithmetic inputs. The negative examples are limited to their stated constructions and models. Read the [consolidated theorem 1.5 erratum](../../../ERRATA.md) and the [related forced-operations extension](https://github.com/eidetic-arithmetic/arithmetic-scales-and-forced-operations/tree/main/research-drafts/forced-operations/continuation-2026-12-26). No new Lean or full independent proof certification asserted.

Fresh Python/SymPy 1.14.0 replay of `python3 check.py` matched the exact original `checks.txt` byte-for-byte on December 26 UTC (including hidden-readout and menu examples, fixed-gap matrices, bounded/finite tests and signed-basis calculations). PDF and source are exact pinned source artifacts, not newly rebuilt. See `SOURCE-BLOBS.tsv` and `SHA256SUMS`.
