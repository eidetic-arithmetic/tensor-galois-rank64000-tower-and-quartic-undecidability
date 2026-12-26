# The Galois theory of possible methods: rational reference budgets

Research draft by Jason Gray, assisted by OpenAI Astra 6.3. Manuscript originally dated December 15, extended **26 December 2026, 01:23:09 UTC** ([original checkpoint](https://github.com/Jason1649/Math/commit/0a5d0d23ff06b955d4c2b1e022e4074b94dc47c4)). Public release **26 December 2026 UTC**; pinned source snapshot 14d4cf83792073c86fa94f1c0b28b3d5bb182447.

[Tensor Galois VII](Tensor-Galois-VII.pdf) · [TeX](Tensor-Galois-VII.tex) · [Checker](check_part_vii.py) · [Recorded output](checks-vii.txt)

The new §§14–18 solve the universal reference problem in the stated rational one-space tensor reconstruction experiment with subspaces allowed before closure. In dimension n>=2 one borrowed map needs rank n-floor(sqrt(n)), several maps need total rank ceil(n/2), and vectors alone need a basis. A positive-root test decides every rank allocation. The claim is for the paper's arbitrary operation-space model, not for arbitrary numerical reconstruction or all Galois realizability. Earlier numerical-period applications rely on their stated comparison input.

Fresh exact Python/SymPy check_part_vii.py replay matched the original output byte for byte: 44 rational libraries, 720 reordering instructions, 240 complementary-minor and 240 marked realization tests; one-map ranks through n=300 and minimum-total allocations through n=48. Finite checks are not full proof or Lean certification. Exact source/PDF and check artifacts; older main paper and editions preserved. See SOURCE-BLOBS.tsv and SHA256SUMS.

**26 December, 06:41 UTC:** [References after tensor closure](closed-systems-2026-12-26/README.md) is a new companion for the closed tensor-operation model, with sharper odd and reductive-even budgets, and the one-anonymous-operation feasibility reduction. This changes the hypotheses, not the earlier arbitrary-subspace result. Its unrestricted even case and verification boundaries are identified in the companion guide.

**26 December, 07:53 UTC:** [Sharp rational weight edition](closed-systems-sharp-2026-12-26/README.md) includes the PDF, finite checker and proof of the exact unrestricted threshold in all rational dimensions; the earlier source-only edition remains available. Its theorem uses tensor closure, not the model of Part VII.
