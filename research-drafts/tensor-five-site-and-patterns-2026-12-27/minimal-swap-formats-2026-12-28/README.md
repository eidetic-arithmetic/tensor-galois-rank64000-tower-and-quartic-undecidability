# The two minimal formats for a local-global tensor swap — 27 December 2026 manuscript, 28 December UTC public research draft

Jason Gray and Nick Etz · Eidetic Arithmetic · Assisted by OpenAI Astra and OpenAI Luna.

[Exact original PDF](Swap-Formats.pdf) · [TeX](Swap-Formats.tex) · [Rational arrays](Swap-Arrays.csv) · [Array checker](swap_arrays.py) · [Source provenance](SOURCE-BLOBS.tsv) · [Independent finite rank check](FRESH-CHECK.md).

This is a dated **research draft**, not an independent certification or a completed Lean proof.

**Claim.** For three-site tensor lists over a number field with geometrically connected joint stabilizer, an everywhere locally soluble permutation whose order modulo that stabilizer is not divisible by four lifts globally if the two smaller site dimensions are at most six and seven, respectively; the third dimension is unrestricted. Consequently, over Q the componentwise minimal ambient formats for an everywhere locally soluble but globally impossible transposition are exactly (5,8,8) and (7,7,7), allowing unused dimensions. Both sharp examples are jointly concise, and both individual stabilizers coincide with the connected joint stabilizer. This closes the two families (6,6,c) and (6,7,c) left by the prior maximum-side bound. The next manuscript below extends the classification to jointly concise realizations. Prescribed exact actions on distinct entries without repetition remain a separate question. General Hasse failures and order-four cycles are different: the (5,6,6) contrast is not a transposition counterexample.

The paper uses the previously published companion [Tensor Origin](../side-seven-and-six-site/Tensor-Origin.pdf), not a hidden private proof. Its original hyperlinks refer to Math's historical source pin 52a29c14fca93c0aeaef5ff135ef8358aecc6e00; every direct cited input matches the following public files byte-for-byte at 007954952612997950bd2918f89a1632ad51d9a9:

- [descent.tex](../side-seven-and-six-site/descent.tex) — `c038e8defbf1b1df4717ebe5113657d9287bde54`
- [quartic-hasse.tex](../side-seven-and-six-site/quartic-hasse.tex) — `75be624c96ce2badcfa480427418b343812115e2`
- [six-site.tex](../side-seven-and-six-site/six-site.tex) — `001f704411f69fe2f310c5e2546b35f80477e8d9`
- [six-bound.tex](../side-seven-and-six-site/six-bound.tex) — `bfed5fcd1faa8f69dcaa584864da8919cc1f4280`
- [connected-permutation.tex](../side-seven-and-six-site/connected-permutation.tex) — `d68a330ad451b78823248a851a3f567413b0642a`
- [seven-swap.tex](../side-seven-and-six-site/seven-swap.tex) — `6ca76915e270fbd066855ac4e4ef2b89b499c128`
- [permutation-groups.tex](../side-seven-and-six-site/permutation-groups.tex) — `760f2108dfa58d4e26637a7086ebcb2fe93b568b`
- [check_connected_permutation.py](../side-seven-and-six-site/check_connected_permutation.py) — `1a63d54d493d1d063a6180a4362554954e38de1b`
- [check_seven_swap.py](../side-seven-and-six-site/check_seven_swap.py) — `b4b6d9194d3fcb9faf1901e16aa21b1c94eafa30`
- [check_permutation_groups.py](../side-seven-and-six-site/check_permutation_groups.py) — `e306e193b55b839cb79520abe600aec86b15ac1c`
- [Tensor-Origin.tex](../side-seven-and-six-site/Tensor-Origin.tex) — `15b2789ad8e6d8ed20c0881d9740a22897d5a863`
- [projected-forms.tex](../side-seven-and-six-site/projected-forms.tex) — `4ba362146ad07dec86e3e7e2b2ebb5184f058b04`
- [dihedral.tex](../side-seven-and-six-site/dihedral.tex) — `9220e65811cce6bbd9db053f2d2dfe830d370dd7`

The source pin for the four new original files is `faf4b24a4fd3df95d184fc07ed0dabf9e405a0c9` (27 December 2026 at 18:30:58 CT / 28 December 00:30:58 UTC). PDF title-page/source and PDF author metadata already credit both authors; the original four files are unmodified. The source reports exact array generation, reversible basis changes and Lie ranks. The fresh check here verifies the rational CSV's flattening and Lie ranks modulo 59 directly, not the full arithmetic proof or reconstruction of the CSV from the biquadratic embedding basis. For the full source-reported array replay run `python3 -B swap_arrays.py` with SymPy and assertions enabled. The earlier public [side-seven and six-site edition](../side-seven-and-six-site/README.md) remains intact.

## Jointly concise continuation

[Jointly concise tensor swaps in every format (PDF)](Concise-Swaps.pdf) · [TeX](Concise-Swaps.tex) · [Square-swap rational array](Square-Swap.csv) · [Checker](concise_swaps.py).

Source pin `8631cf5574a75baeca1396a3c36f9975d9ccf8d5` (28 December 00:45:14 UTC). Both title page and PDF metadata credit Jason Gray and Nick Etz; the original preserves OpenAI Astra and Luna acknowledgments. The subsequent paper claims a complete sorted-format classification for jointly concise rational pairs with geometrically connected joint stabilizer, with global exclusions over every number field. In each row require `b ≤ c ≤ 2ab − r`:

| a | b | r | Additional congruence |
|---|---|---|---|
| 5 | 8 | 8 | c ≡ 0 mod 4 |
| 5 | 9 | 8 | c ≠ 3 mod 4 |
| 5 | ≥10 | 8 | none |
| 6 | 8 | 8 | c even |
| 6 | ≥9 | 8 | none |
| 7 | ≥7 | 7 | none |
| ≥8 | ≥a | 5 | none |

No formats outside the listed rows are claimed. The new 6 × 8 × 10 example uses the repeated plane and the square of a non-norm, distinct from the earlier dihedral comparison in the same size. Requirements that each tensor individually be concise, that both individual stabilizers equal the connected joint stabilizer, and that every forward equivalence is a swap remain separate. The finite coverage check on 279,840 sorted formats and the square-array joint flattening/Lie ranks were independently reproduced; the unbounded theoretical proof and stabilizer/realization claims are still research claims, not formal verification or external referee certification. Run `python3 -B concise_swaps.py` without arguments to replay the original source's full finite check; the published originals are unmodified.

Besides [Swap-Formats.tex](Swap-Formats.tex), its direct cited companion sources match the following already-public files exactly:

- [norm-character.tex](../side-seven-and-six-site/norm-character.tex) — `f78c9790ae38f461e107b64e07df884e617f93bd`
- [permutation-groups.tex](../side-seven-and-six-site/permutation-groups.tex) — `760f2108dfa58d4e26637a7086ebcb2fe93b568b`
- [dihedral.tex](../side-seven-and-six-site/dihedral.tex) — `9220e65811cce6bbd9db053f2d2dfe830d370dd7`
- [Tensor-Origin.tex](../side-seven-and-six-site/Tensor-Origin.tex) — `15b2789ad8e6d8ed20c0881d9740a22897d5a863`
- [six-site.tex](../side-seven-and-six-site/six-site.tex) — `001f704411f69fe2f310c5e2546b35f80477e8d9`
- [seven-swap.tex](../side-seven-and-six-site/seven-swap.tex) — `6ca76915e270fbd066855ac4e4ef2b89b499c128`
