# Odd-order asymptotic tensor rank: dated research papers

**Historical research draft, published 23 December 2026.** Original manuscripts dated 13 December 2026.

**Important update.** Later public results on 22 December establish the exact odd-order exponent and supersede the upper estimates and the approximate three-party reduction in the manuscripts below. The present release records an earlier research route and does not claim priority, independence, or a stronger result.

For a field $k$, define $\sigma_r(k)$ as the supremum over tensor sizes and nonzero equal-format $r$-tensors of the logarithmic asymptotic rank. Let $\tau_m(k)$ denote the corresponding supremum for the format $(n^m,n^m,n)$ in base $n$. The [original paper](odd-rank.md), Theorems 1–4, gave the bound $\sigma_{2m+1}=m+\Theta(1/m)$ and $\tau_m\le\sigma_{2m+1}\le\tau_m+O(m^{-2})$ using a tube estimate in the CAT(0) spectral space. The [companion](unbalanced-rank.md) provides the weighted-median argument used for the tube estimate, as well as a sufficient quadratic gap for thin formats.

**Current comparison, 23 December.** [Yilin Liu, Theorems 1–2](https://hexagonmath.org/pdf/2612.05939v1) proves over every field
$$
\sigma_{2m+1}(k)=\frac{m^2}{\sqrt{m^2-\frac14}}.
$$
The same value is given by the exact rectangular three-factor formula in [Alman, Conner, Michałek and Vassilevska Williams, Theorems 1.1–1.2](https://hexagonmath.org/pdf/2612.05793v1) applied to $(m,m,1)$. Thus $\sigma_{2m+1}=\tau_m$ exactly. [Ruiqing Yan and Ting Gan, Theorem 1.1](https://hexagonmath.org/pdf/2612.05934v1) independently supplies a three-group formula for arbitrary dimension growth rates and an upper bound in every fixed format (asymptotic sharpness is not a claim that every fixed-size format attains the maximum). These papers strengthen the older estimates. The earlier order-of-error theorem appeared publicly in [Tomar's December 18 revision](https://github.com/tejasvi/euclidean-prices-tensors-graphs/commit/deaaec1dea6c09618705799ac9e2b470ad0423e2); the original project record dates its private manuscript's main-branch entry to 13 December. Private and public timestamps do not establish independence. The manuscripts retain their original wording and links for provenance; read their priority language against this update rather than as a present literature assessment.

The papers use the cited exact spectral extensions and primal geometry, spectral duality, and Zhou's lower bound. They concern asymptotic **tensor rank**, not partition rank. The [verification record](VERIFICATION.md) reports only arithmetic fixture checks, not formal or independent verification of the manuscript proofs. The source files are reproduced byte-for-byte; see [source provenance](SOURCE-BLOBS.tsv).