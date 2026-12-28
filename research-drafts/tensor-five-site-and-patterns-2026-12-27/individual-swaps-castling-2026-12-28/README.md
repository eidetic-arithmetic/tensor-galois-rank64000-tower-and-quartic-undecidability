# Individual tensor swaps and castling — 27 December 2026 manuscript, 28 December UTC public research draft

Jason Gray and Nick Etz · Eidetic Arithmetic · Assisted by OpenAI Astra and OpenAI Luna.

[Exact PDF](Individual-Swaps.pdf) · [TeX](Individual-Swaps.tex) · [Rational 6 × 8 × 10 arrays](Individual-6810.csv) · [Format decision/checker](strong_swaps.py) · [Array checker](individual_6810.py) · [Source provenance](SOURCE-BLOBS.tsv) · [Fresh finite checks](FRESH-CHECK.md).

**Research draft**, not an independent proof audit, completed Lean formalization or peer-reviewed claim. It extends the previously public [ambient and jointly concise swap classifications](../minimal-swap-formats-2026-12-28/README.md) to the stronger condition that each tensor has full support on every site and the two *full* stabilizers coincide and are geometrically connected. The rational examples are locally swappable over every completion but not globally, and every geometric forward equivalence is an actual exchange once such an exchange exists.

Sort dimensions `a ≤ b ≤ c`. In the **reduced range** `2c ≤ ab`, the paper claims the following exact classification (no other rows succeed):

| a | b | c modulo 4 |
|---|---|---|
| 5 | 8 | 0 |
| 5 | 9 | 0,1 |
| 5 | 10 | 0,1,2 |
| 5 | ≥11 | all |
| 6 | 8 | 0,2 |
| 6 | 9 | 0,1,2 |
| 6 | ≥10 | all |
| ≥7 | ≥a | all |

The general test rejects when the residue/dimension table fails or `c ≥ ab`, accepts when reduced after that check, and otherwise replaces `c` by `ab − c`, sorts and repeats ("castling"). Every acceptance has a claimed rational construction; early rejections and rejections along paths with individual support retained exclude examples, including every example with reductive common stabilizer. The new finite cutoff is **largest side 5806**. The proof supplies additional alternating-path and graded-contraction exclusions and the checker gives a three-way verdict yes/no/? for arbitrary triples. This is **not** an unrestricted decision theorem. The first indicated open larger case is `(5,1212,5807)`: possible support loss at the 53-site after successive replacements could invalidate the naive rejection. A first loss on the initial two replacements is ruled out. Both individual and joint Lie action ranks for the new integer array pair in format 6 × 8 × 10 are 195 modulo 59 out of 200, with individual flattening ranks (6,8,10).

The exact five-artifact edition was recorded at `cc256b889a52bbffcd7f20016294ea14220b6ba7` and remain byte-identical at checked Math source pin `60400a70c04b884dabd0b4114d6925f041e2684a` (28 December 2026 02:42:11 UTC). Both authors appear in the exact TeX and original PDF metadata. The paper's historical private hyperlinks use `8631cf5574a75baeca1396a3c36f9975d9ccf8d5`; all five direct cited proof inputs match already-public files at 270352b38f83baed94ea89e4c3f6fecef9bcb4e5 exactly:

- [connected-permutation.tex](../side-seven-and-six-site/connected-permutation.tex) — `d68a330ad451b78823248a851a3f567413b0642a`
- [Swap-Formats.tex](../minimal-swap-formats-2026-12-28/Swap-Formats.tex) — `66f6a68320fe9aa0bcf6891960491e0d1c646e23`
- [Concise-Swaps.tex](../minimal-swap-formats-2026-12-28/Concise-Swaps.tex) — `4d663ad3ac7d4c544b527177fb936bc34df86064`
- [Tensor-Origin.tex](../side-seven-and-six-site/Tensor-Origin.tex) — `15b2789ad8e6d8ed20c0881d9740a22897d5a863`
- [seven-swap.tex](../side-seven-and-six-site/seven-swap.tex) — `6ca76915e270fbd066855ac4e4ef2b89b499c128`

The supplied checkers use Python 3, standard library only. Run `python3 -B strong_swaps.py` and `python3 -B individual_6810.py` (assertions enabled). The fresh checks independently translated their finite calculations into JavaScript: core and attachment ranks, projective tests, 20,300 reduced construction-range comparisons, 3,905,226 upper-range candidates up through 5806, exact integer regeneration of all 136 entries, both individual/joint flattening and Lie ranks, four split reductions and 61,440 swap coefficient identities. This verifies the finite witnesses/checks, **not** the unbounded castling converse, arithmetic local/global obstruction, or connectedness of the full stabilizers without the written proof.
