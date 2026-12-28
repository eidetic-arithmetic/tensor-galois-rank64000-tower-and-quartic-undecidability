# Common quotients from three simultaneous ranks

**Jason Gray and Nick Etz** · Research note with AI assistance from Codex and GPT-6 Luna readers.

The [corner comparison](Tensor-Corners.tex#L74-L116) recovers the semisimple quotient. We retain its ordered unital input convention and change the observation. The maximum below returns the largest dimension of an algebra that is a quotient of **both** inputs. In particular it detects all radical products. The witness even determines the two quotient maps up to a common isomorphism.

## The observation

Work over any field $k$. Normalize each multiplication tensor $T:U\times V\to W$ by any two invertible slices, giving the product
$x\cdot y=T(R_v^{-1}x,L_u^{-1}y)$ on $W$. In algebra coordinates this is $x(uv)^{-1}y$. Left multiplication by $(uv)^{-1}$ identifies this law with the original one. Thus changing any of the three site bases independently or changing the normalizing slices only transports the resulting algebra by an isomorphism.

Form $R=A\otimes_k B^{\mathrm{op}}$, retaining its two unit subspaces $P=A\otimes 1$ and $Q=1\otimes B^{\mathrm{op}}$. For a subspace $L\subset R^*$ of dimension $r$, stack the scalar output slices to form
$$
 F_L:R\longrightarrow\operatorname{Hom}_k(R,L^*),
 \qquad F_L(y)(x)(\lambda)=\lambda(xy).
$$
The test accepts if
$$
 \operatorname{rank}F_L
 =\operatorname{rank}(F_L|_P)
 =\operatorname{rank}(F_L|_Q)=r. \tag{1}
$$
Return the maximum accepted $r$, denoted $c(A,B)$, allowing $L=0$. The same output subspace is used three times. The test uses no proposed isomorphism, basis, splitting field, radical, or simple-factor labels. It does retain the factors when forming the mixed tensor and allows an arbitrary common output subspace. This is more information than separate minima on idempotent corners or access to an unmarked product alone. As in the corner comparison we price observations, with no algorithmic assumption about searching over $k$.

## The common quotient theorem

**Theorem.** The accepted $r$-planes are in bijection with triples
$$
 (I,J,\phi),\qquad I\triangleleft A,\quad J\triangleleft B,\quad
 \phi:B/J\xrightarrow{\sim} A/I,\qquad \dim_k(A/I)=r,
$$
where the ideals are two-sided. We allow the zero quotient. Consequently
$$
 A\simeq B\quad\Longleftrightarrow\quad
 c(A,B)=\dim_k A=\dim_k B.
$$
The three readings $c(A,A),c(B,B),c(A,B)$ also suffice without an external dimension bound. Their first two values sum to at least twice the third, with equality precisely for isomorphic inputs.

**Proof.** Put $K=\ker F_L$. For $y\in K$ and $s\in R$, associativity gives $\lambda(x(sy))=\lambda((xs)y)=0$, so $K$ is a left ideal. Taking $x=1$ gives $L\subset K^\perp$. The first rank condition gives equality by dimensions. On $M=R/K$ use the commuting left $A$ and right $B$ actions and write $m=1+K$. The two restricted ranks are exactly the dimensions of $Am$ and $mB$. Thus
$$
 Am=M=mB .
$$
If $am=0$, then $a(mb)=0$ for every $b$, so $a$ kills $M$. Likewise $mb=0$ implies that $b$ kills $M$ on the right. Their kernels $I,J$ are therefore two-sided ideals. Both quotient maps onto $M$ are vector space isomorphisms after factoring out their kernels. Define $\phi$ by $mb=\phi(b+J)m$. It preserves the unit and
$$
 m(bb')=(mb)b'=\phi(b+J)\phi(b'+J)m.
$$
This proves multiplicativity in the required order. In the identification $M=A/I$ the quotient projection is
$$
 \pi(a\otimes b^{\mathrm{op}})=(a+I)\phi(b+J). \tag{2}
$$
In particular the triple recovers $L$ as $(\ker\pi)^\perp$.

Conversely, from a triple give $A/I$ the commuting actions by left multiplication and right multiplication through $\phi$. Equation (2) is evaluation of this $R$-action on the identity. Its kernel is a left ideal and each axis surjects. With $L=(\ker\pi)^\perp$, the left ideal property gives $\ker\pi\subseteq\ker F_L$ and $x=1$ gives the reverse inclusion. This proves (1) and shows both constructions are inverse. The zero case is immediate. $\square$

For example over every field take $A=k[t]/(t^4)$ and $B=k[x,y]/(x^2,y^2)$. The old counts agree. The maximum here is **two**. Every quotient of $A$ of dimension at least three has a radical element with nonzero square. More specifically its radical has nonzero square ideal and one-dimensional cotangent space. A three-dimensional quotient of $B$ kills $xy$ because every nonzero ideal contains $xy$ (multiply a nonzero linear term by $x$ or $y$). Its radical has square zero. The four-dimensional algebras have different nilpotency indices. Both map onto the dual numbers.

## Counting and the amount of simultaneous information

Over a finite field let $N_r(A,B)$ count the accepted subspaces and let $q_C(A)$ count ideals giving quotient isomorphic to $C$. The bijection yields
$$
 N_r(A,A)+N_r(B,B)-2N_r(A,B)
 =\sum_{\dim C=r}|\operatorname{Aut}_k C|
          \big(q_C(A)-q_C(B)\big)^2,
$$
summing once per isomorphism class. Thus one obtains the positive pairing on actual quotients, including nonsemisimple ones. For arbitrary fields the maximum test avoids subtraction of infinite cardinals.

One can also allow $s$ output functionals with stacked rank $r\ge s$, keeping both restricted ranks equal to $r$. For a given triple the minimum $s$ is the least number of generators of $(A/I)^*$ under precomposition by two-sided multiplications. Indeed the row space of the stacked map is the span of $\lambda(x\,\cdot)$, which must be precisely the full pullback of $(A/I)^*$ by (2). As $x$ varies, its action on $A/I$ spans all maps $z\mapsto azb$ and their sums. This proves both directions. For $C=k\oplus V$ with $V^2=0$ and $\dim V=d\ge1$, restriction of each generated orbit to $V$ spans at most one dimension, since $azb$ is a scalar multiple of $z$ there. Conversely a dual basis on $V$, extended by zero at the unit, generates also the unit coordinate by multiplication with a suitable element of $V$. Thus the full comparison of $C$ with itself requires exactly $d$ slices in this variant. A bounded number of scalar slices cannot replace the stack in general.

## The nonunital boundary

If a single underlying vector space for all sites is supplied, adjoin a unit to both possibly nonunital algebras and use the full-dimension test on the unitizations. Require in addition that
$\operatorname{rank} F_L$ on the sum of the two original nonunital axes be their common original dimension. Each image separately has that dimension, so this forces their equality. The recovered isomorphism carries one original algebra onto the other, and any original isomorphism extends this way.

With independently based sites and no unit promise, universal reconstruction is impossible even before taking cuts. On the space with basis $e_1,e_2,z$, compare the laws with sole nonzero basis products $e_1e_2=z$ and $e_1e_1=z$. Both are associative since every triple product vanishes. Only the second is commutative. Swapping the two names in the second input alone identifies their ordered tensors. This explains the role of the unit promise in the theorem.
