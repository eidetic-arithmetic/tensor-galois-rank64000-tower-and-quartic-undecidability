# Erratum to Theorem 1.5 (23 December 2026)

This notice concerns the [18 December public manuscript, commit 91d9b113](https://github.com/eidetic-arithmetic/tensor-galois-rank64000-tower-and-quartic-undecidability/blob/91d9b113eb535ca7c8e65022f4756f6f0bb2bc16/papers/tensor-galois-rank64000-tower-and-quartic-undecidability/Tensor-Galois-Rank64000-Tower-and-Quartic-Undecidability.tex#L136-L145). Two statement corrections are necessary; they align the statements with their construction and proof. The original dated PDF and TeX remain unchanged pending a consolidated corrected edition. Read them together with this notice.

## 1. Theorem 1.5(i): positivity on the transverse Hessian kernel

In the hypothesis, replace “restrict to a positive-definite quartic on the Hessian kernel” with:

> whose quartic restriction to a transverse complement of the ray within the Hessian kernel is positive definite.

The radial direction necessarily belongs to the full Hessian kernel and has quartic value zero. For the displayed construction, writing $N=x^2-2y^2$, $S=\|z\|^2+\|w\|^2$ and $u=(\sqrt2,1,0,0,0)$, the quadratic part at $u$ is $2(dN)^2+2(dh)^2$. Thus the kernel is $\{dN=0,dh=0\}$, spanned by the radial direction and the $(z,w)$ directions. Its restriction is $2S^2+2\sum_i Q_i(z,0)^2$, independent of the radial displacement and of the parameter, and strictly positive when $(z,w)\ne0$.

In [Step 1](https://github.com/eidetic-arithmetic/tensor-galois-rank64000-tower-and-quartic-undecidability/blob/91d9b113eb535ca7c8e65022f4756f6f0bb2bc16/papers/tensor-galois-rank64000-tower-and-quartic-undecidability/Tensor-Galois-Rank64000-Tower-and-Quartic-Undecidability.tex#L591), replace the second reference to “the Hessian kernel $\{h=0\}$” with “the Hessian kernel $\{dN=0,dh=0\}$”; the parameter term vanishes there since it is divisible by $h^2$. The entire Hessian-kernel restriction is indeed **fixed** as the parameter varies. It is not positive definite on the entire kernel. The explicit budget-one reduction is unchanged. For soluble instances the number of hits through height $H$ is $\Omega(\sqrt H)$, so the lower limit of the point count divided by $\log H$ is positive (indeed infinite); insoluble instances have no hits. This is the point-count meaning of the logarithmic lower density assertion, not a reciprocal-height weighted average.

## 2. Theorem 1.5(ii): the correct addition test quantifies over all small errors

Let $E$ be a transverse complement to the ray, $W_0=\ker(Q|_E)$, and choose $V_0$ with $E=V_0\oplus W_0$. The quadratic form $Q$ is positive definite on $V_0$. This replaces the incorrect wording “kernel ... on $V_0$” in the statement.

Condition (c) must read:

> There exist $C>0$ and $\delta>0$ such that for **every** pair $e_1,e_2\in E$ with $\|e_1\|,\|e_2\|<\delta$,
> $$
> F(u+e_1+e_2)\le C\big(F(u+e_1)+F(u+e_2)\big).
> $$

Choose the neighborhood small enough that these points lie in the cone. This is the all-error condition already used in the [proof of the reverse implication](https://github.com/eidetic-arithmetic/tensor-galois-rank64000-tower-and-quartic-undecidability/blob/91d9b113eb535ca7c8e65022f4756f6f0bb2bc16/papers/tensor-galois-rank64000-tower-and-quartic-undecidability/Tensor-Galois-Rank64000-Tower-and-Quartic-Undecidability.tex#L624). It is equivalent to positivity of the completed-square residual $J$; the split-input inequality restricted to $e_1\in V_0$, $e_2\in W_0$ is weaker and holds even when $J$ vanishes.

Indeed, writing each error in its two components, if $J>0$ off zero the weighted leading form gives $F(u+v+w)\asymp\|v\|^2+\|w\|^4$ and the triangle inequality works on arbitrary pairs. If $J(w_0)=0$ for $w_0\ne0$, use $e(t)=tw_0+t^2B(w_0,w_0)$. The fourth-order term vanishes on $e(t)$, the fifth-order coefficient vanishes by nonnegativity for both signs, and thus $F(u+e(t))=O(t^6)$. But $F(u+2e(t))=4Q(B(w_0,w_0))t^4+O(t^5)$ with positive fourth-order coefficient. The diagonal pair alone contradicts a uniform $C$.

For a direct calculation using the paper's [sharpness example at line 632](https://github.com/eidetic-arithmetic/tensor-galois-rank64000-tower-and-quartic-undecidability/blob/91d9b113eb535ca7c8e65022f4756f6f0bb2bc16/papers/tensor-galois-rank64000-tower-and-quartic-undecidability/Tensor-Galois-Rank64000-Tower-and-Quartic-Undecidability.tex#L632), put
$$
G=h^4+2(x^2-2y^2-h^2)^2+2(w^2-yh)^2+h^2w^2
$$
and $u=(\sqrt2,1,0,0)$, $e=(0,0,t^2,t)$. Then
$$
G(u+e)=3t^8+t^6,\qquad G(u+2e)=48t^8+16t^6+8t^4.
$$
The ratio $G(u+2e)/(2G(u+e))$ tends to infinity. In contrast, for the split components $v=(0,0,t^2,0)$ and $w=(0,0,0,t)$ the split inequality with $C=1$ holds for $0<t\le1$, with difference $t^4(4-t^2)$. The general split inequality is automatic by weighted-degree bounds. The disappearance of curved escape on the integer lattice in this particular $G$ example (where $h$ must eventually vanish) is not a general assertion about all quartics below the square-root scale.

The attached [SymPy script](errata/pub33_quartic.py) reproduces both checks; [fresh output](errata/pub33_quartic.txt) records the rank-two Hessian, radial kernel, fixed restriction, and divergent arbitrary-pair ratio. Run `python3 -I errata/pub33_quartic.py`.

## 3. Precise Lean scope

The phrase “100% unconditional Theorem 1.5(i)” in the manuscript's crosswalk should read “unconditional budget-one **feasibility and infinitude** parts of Theorem 1.5(i).” The two exact declarations in [QuarticDPRMUnconditional.lean, lines 341–395](https://github.com/eidetic-arithmetic/tensor-galois-rank64000-tower-and-quartic-undecidability/blob/91d9b113eb535ca7c8e65022f4756f6f0bb2bc16/Lean/QuarticDPRMUnconditional.lean#L341-L395) prove noncomputability of those two predicates, without an external DPRM hypothesis. The additional growth, logarithmic density, affine-menu nonexistence, radial Hessian class description, and the full arbitrary-error criterion are prose arguments, not additional end-to-end Lean undecidability theorems. The existing Lean algebraic identity, conditional bounds, Pell and slack-family declarations remain their specific formal ingredients. This notice does not change the Lean modules or claim a fresh full replay.

The later [ternary quartic draft](research-drafts/ternary-quartic-budget/README.md) states the residual on a genuine transverse kernel; its cone and arithmetic classification are separate from the high-dimensional negative construction.
