# Arithmetic when every comparison succeeds over every completion

**Jason Gray and Nick Etz**

*Research draft with mathematical and drafting assistance from OpenAI Codex.*

## The result

There is a fixed rational three-site tensor comparison on a
semisimple rational linear reading with unit spectrum such that

* every sample is equivalent to the target over $\mathbb R$
  and over every $\mathbb Q_p$,
* the single rational answer, with addition on the indices,
  defines multiplication on the original indices.

There are unital examples in a single geometric orbit with
**four registers in $8\times8\times8$**, and **two registers
in $14\times14\times14$**. The latter count of registers is
minimal. The two-register example also works in
$13\times14\times14$ if a unit is not required.
All samples are concise.

The stabilizers here are disconnected. A real change of basis
may exchange two distinguished lines. That exchange requires
a square root of two over the rationals. At each finite place
we can instead preserve the two lines. This separates the
unrestricted question from the remaining question with
connected stabilizer.

## An eight-dimensional product

Over any characteristic-zero field take a basis $1,e,f,g$
and a four-space $V$ with dot product $S$. Give $A_a$ a
commutative bilinear product, for $a\ne0$, with unit $1$ and

$$
  e^2=1,\quad f^2=1+e,\quad g^2=2(1-e),\quad
                      xy=aS(x,y)e\quad (x,y\in V).
$$

The cross products between the four summands $e,f,g,V$ vanish.
The product is unital, hence concise. A change of basis is
allowed **independently at each of the three sites**.

**Comparison lemma.** Over a field $k$ as above, $A_a$ is
equivalent to $A_1$ if and only if one of the following holds.

1. $S$ admits a similitude of multiplier $a$.
2. $2$ is a square in $k$ and $S$ admits a similitude of
   multiplier $-a$.

### Recovering all the input changes

Write $s$ for the unit coordinate, $W=\langle e,f,g\rangle+V$,
$U=\langle f,g\rangle+V$. Use $z$ for the $e$ coordinate
and $u$ for the $U$ coordinate. A slice with dual coefficients
$r,m$ on $1,e$ restricts on $W\times W$ to

$$
       \operatorname{diag}\big(r,\ r+m,\ 2(r-m),\ ma I_4\big).
$$

If $m\ne0$ this has rank at least four. If $m=0$, $r\ne0$
it has rank three. Thus the slices of rank at most two are
exactly $s\ell(u')+s'\ell(u)$, $\ell\in U^*$. Their nonzero
left kernels span $W$ and intersect in $\langle e\rangle$,
and the same holds on the right. Normalize the two input
changes to preserve $s$ by dividing by their nonzero quotient
scalars. Such scalars can be absorbed at the output.

Pullback of these low slices requires a common invertible map
$h$ on $U$ and opposite translations $v,-v$ along $s$.
The two $e$ coordinates have the form
$\alpha z+l(u)+c s$ and $\beta z'+l'(u')+c's'$,
where $\alpha\beta\ne0$. Pull back the unit-coordinate slice
of the target. Its rank on $W\times W$ is three, so the
corresponding source slice has $m=0$ and $r=\alpha\beta$.
The $z,u'$ and $u,z'$ terms give $l=l'=0$. Thus $h$
preserves the form $B=\operatorname{diag}(1,2,0_4)$ up
to multiplier $r$. The $z,s'$ and $s,z'$ terms give $c=c'=0$.
The $s,u'$ and $u,s'$ coefficients must agree, so
$B(v,hU)=0$. This puts $v$ in $V$. The unit-unit coefficient
now gives $r=1$.

For the target $e$ slice, the $z,z'$ term forces $r=0$ in
its source expansion. The $s,z'$ and $z,s'$ terms then give
$\alpha=\beta=m$, which we denote by $\sigma$. Thus
$\sigma^2=1$. On $U$ the required congruence is

$$
       h^{\mathsf T}\operatorname{diag}(1,-2,I_4)h
                 =\sigma\operatorname{diag}(1,-2,a I_4).
$$

The opposite translations have to vanish by the same mixed
coefficient comparison since the form on the left is
nondegenerate. As $h$ preserves the radical $V$ of $B$, the
last display shows it also preserves its complementary plane
$\langle f,g\rangle$, by orthogonality. On $V$ its multiplier
is $\sigma a$. On the plane it preserves
$\operatorname{diag}(1,2)$ and takes
$\operatorname{diag}(1,-2)$ to $\sigma$ times itself.
For $\sigma=1$ the identity suffices. For $\sigma=-1$ it must
swap the two lines, by adding and subtracting the forms.
This requires and suffices for $2$ to be a square, via
$f\mapsto g/\sqrt2$, $g\mapsto\sqrt2 f$.
Conversely each such choice with $e\mapsto\sigma e$ gives
an algebra isomorphism directly. This proves the lemma.

### Consequences over the completions

The dot product on four coordinates is the norm of the
quaternion algebra $(-1,-1)$. Left multiplication by an
element of norm $u\ne0$ is a similitude of multiplier $u$.
Every positive rational is such a norm by the four-square
theorem, after clearing a square denominator. Over every
$\mathbb Q_p$ all nonzero multipliers occur. For example,
in each $p$-adic square class choose a positive rational by
density and openness of the square classes, then rescale
its four-square representation.

Consequently for $a\in\mathbb Q^\times$,

$$
   A_a\simeq_{\mathbb Q}A_1\iff a>0,\qquad
   A_a\simeq_{\mathbb Q_v}A_1\quad\text{for every place }v .
$$

At infinity choose $\sigma$ so that $\sigma a>0$, using the
exchange exactly when $a<0$. Over $\mathbb Q$ that exchange
is unavailable. The comparison lemma gives a nonconstant
two-valued map on the geometric stabilizer via $\sigma$,
exhibiting the disconnectedness.

## Four registers

Use the [two independent rational rotations](rotations.tex#L82)

$$
       \xi_1=(3+4i)/5,\quad \xi_2=(5+12i)/13,\quad
       b_j(n)=\operatorname{Im}(\xi_j^n).
$$

At index $n-1$ for $n\ge1$ compare
$b_1(n)A_{b_2(n)/b_1(n)}$ to $A_1$. The two sine
coordinates never vanish and the tensor entries are linear
in them. Both initial rotation vectors are rational in real
coordinates. Scalar multiples of a unital product by a nonzero
scalar are unital and equivalent to the original product.
By the lemma the rational bit is exactly $b_1(n)b_2(n)>0$.
The [three-query concordance identity](rotations.tex#L97)
and [recovery of the two orders](rotations.tex#L4) therefore
give multiplication as in that construction. Every local bit
is constantly affirmative.

## Keeping two registers

Use the rational recurrence from
[the valuation character](norm-character.tex#L61), with $j^2=-5$,

$$
 C_n+jD_n=\left(\frac{11+12j}{29}\right)^n,\qquad t_n=D_n/C_n.
$$

At index $n-1$, $n\ge1$, take the direct sum

$$
             C_n\big(P_{t_n}\oplus A_{1-t_n}\big)
                   \quad\text{against}\quad P_1\oplus A_1,       \tag{1}
$$

where $P_t$ is the [six-dimensional unital product](six.tex#L112)
obtained from $M_t$ by fixed changes of coordinates.
Both product families are affine in their subscripts.
Thus (1) is a linear reading of $(C_n,D_n)$, and
$C_n,D_n,C_n-D_n$ are all nonzero by the valuation calculation.
The two eigenvalues are conjugates of modulus one.

### Why the summands cannot mix

For a concise bilinear map $T$ use its centroid, the triples
of endomorphisms $(L,R,H)$ satisfying

$$
        T(Lx,y)=T(x,Ry)=H T(x,y).
$$

It is carried by any comparison to the corresponding centroid
by sitewise conjugation. For a direct sum of concise maps
each triple is block diagonal. Testing on inputs from distinct
summands annihilates the off-diagonal input blocks by
conciseness, and the images span the output. Thus the
centroid of the sum is the product of the centroids.

For a unital product each centroid triple is multiplication
on all three sites by one element $z$, by testing with the unit.
In $A_a$ the identity $(ze)e=z(e^2)$ kills the $f,g,V$ parts
of $z$. Then $(zf)f=z(f^2)$ kills its $e$ component.
The centroid is scalar.

For $M_t$ use its [geometrically diagonal stabilizer](six.tex#L55).
A centroid element gives stabilizer triples
$(I+xL,I,I+xH)$ and $(I,I+xR,I+xH)$ for all but finitely
many $x$. Hence its three maps are diagonal in the split
coordinates, dualizing the output as necessary. The three
values must agree on each support triple. The
[displayed support](six.tex#L45) is connected. Indeed every
lowercase label meets all the lowercase labels from both
other sites, and each capital label meets two lowercase labels.
Hence this centroid too is scalar, also after the fixed
changes giving $P_t$.

The two primitive centroid idempotents have distinct ranks
six and eight. They must be preserved individually. This
proves that the comparison is the conjunction of its two
block comparisons, over every extension.

### The rational and local answers

The six-dimensional block [succeeds over every completion](six.tex#L8)
and succeeds over the rationals exactly when $v_2(n)$ is
odd. Thus every local comparison in (1) succeeds. Over
$\mathbb Q$ the answer is exactly

$$
               v_2(n)\text{ odd}\qquad\text{and}\qquad 1-t_n>0.
$$

This is [the two-register predicate with coefficient one](tower.tex#L153).
The [recovery of the valuation order and the rotation interval](tower.tex#L177)
defines multiplication on the original indices with addition.
One register only gives scalar multiples of one tensor,
so two are necessary.

Alternatively use the [five by six by six pencil](hasse-rectangle.tex#L12)
$X_t$ in place of $P_t$. Its centroid is scalar since its
slice space contains the identity and generates the full
matrix algebra by the [matrix unit calculation](hasse-rectangle.tex#L50).
Indeed the two endomorphisms on the six-spaces coincide on
the identity slice and commute with every other slice. Once
they are scalar, conciseness fixes the five-space endomorphism.
The same proof gives the announced rectangular example.

## What remains

Can a **connected** stabilizer give multiplication while every
local answer is affirmative? The connected lower bound is
[$5\times6\times6$](hasse-rectangle.tex#L3).
The [connected arithmetic construction in that format](global-566.tex#L9)
uses finite-place failures on some even times. The construction
above uses an exchange of components at infinity. Neither
mechanism settles the connected question.
