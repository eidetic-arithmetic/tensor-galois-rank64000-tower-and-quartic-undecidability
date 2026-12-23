# Asymptotic tensor rank at a thin end of the format diagram

Research manuscript, 13 December 2026.

Let $T$ be a three-tensor over any field, of local ranks $D,r,s$, with $D\ge 2$. Put $b=\log_D r$ and $c=\log_D s$. The asymptotic rank $\widetilde R(T)=\lim_{m\to\infty}R(T^{\boxtimes m})^{1/m}$ is at least $D$ by flattening. We give a quadratic sufficient gap in the second local rank for equality.

**Theorem 1.** For $0\le c\le 1/100$,
$$
                      b\le 1-3c^2 \quad\Longrightarrow\quad \widetilde R(T)=D .
$$
The constant $3$ may be replaced by any fixed $A>5/2$ for sufficiently small $c$ depending on $A$.

The order of the gap is necessary. For any fixed $A<1/2$, arbitrarily small $c>0$ admit tensors above the first flattening exponent with $b\le 1-Ac^2$. We give the argument below. Our theorem concerns each individual tensor, with no size threshold on $D$. For example there is no loss in the asymptotic exponent of coordinatewise bilinear convolution with arbitrary table when one dimension has logarithm $c$ times that of the output and the other has logarithm $(1-3c^2)$ times that of the output.

[Liu, Corollary 3.4](https://hexagonmath.org/pdf/2611.00972v1) gives equality when $b\le g(1-u)$ and $c\le g(u)$ for $g(u)=\sqrt{u^3(4-3u)}$. This corresponds at this end to $1-b\sim 3(c/2)^{4/3}$. For small $c$, our range reaches closer to the diagonal $b=1$. The mechanism is to compare two different kinds of curvature. A defect in the transverse component of a Euclidean comparison forces an excess of distances on the original three rays. A quadratic inequality for the three wires then recovers the missing curvature.

## 1. Geometric inputs

We use [Alman, Michałek and Vassilevska Williams, *Upper and lower bounds for the universal asymptotic rank exponent*](https://hexagonmath.org/pdf/2611.01211v1), abbreviated AMVW, including their formulation of the exact extension and Euclidean theorems of [OpenAI](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/history.md), and their Theorem 7.1 from Amanov, van den Berg and Zuiddam. Here are the precise facts needed.

* A three-party spectral point extends to compatible logarithmic tensor values in a complete CAT(0) space. The logarithmic price of a dimension-two wire is distance and that of a common binary label on a set $S$ of sites is denoted by $\delta(S)$. The latter is monotone under inclusion, and equals one on the original three sites. For a nonzero tensor at these sites the logarithm of its spectral value in base $D$ is at most the sum of distances to any one new site, weighted by $(1,b,c)$, by transporting its local supports there. It suffices by spectral duality to upper bound this sum by one at its minimum, for every spectral point. See AMVW §§2–3. The argument may be applied over an algebraic closure by invariance of asymptotic rank under algebraic extension as in AMVW.
* Choose a weighted median $o$, a minimizer of this sum. It exists by weak compactness for bounded convex minimization in a complete CAT(0) space, or directly by intersecting the nested nonempty closed bounded convex sublevel sets at levels tending to the infimum. The nested intersection assertion follows by projecting one fixed point onto these sets. The squared projection distances increase to a bounded limit, and the Cauchy property follows from AMVW Lemma 3.4. Project $o$ to the closed convex hull of the original three sites. The sum can only decrease.
* Write $x,y,z$ for the distances to $o$, and $e_1,e_2,e_3$ for the corresponding unit directions whenever the radius is positive. In the tangent cone at $o$ the tips $v_i$ have these radii and directions. With $0$ its apex,
$$
                       F=\delta(\{0,v_1,v_2,v_3\})\le 1 .                    \tag{1}
$$
This is AMVW Lemmas 5.1–5.2 and equation (5.5), independent of the weights. Write $\theta_{ij}$ for the link angle between directions $i,j$ and $d_{ij}$ for the cone distance between tips. The cone cosine law holds. First variation gives, for every link direction $a$,
$$
       \sum_{i:v_i\ne0} w_i\cos \angle(a,e_i) \ \le\
                         \sum_{i:v_i=0} w_i,\qquad (w_1,w_2,w_3)=(1,b,c).
                                                                            \tag{2}
$$
Indeed a tip at the apex contributes its weight to the one-sided derivative, and all other terms differentiate as in AMVW Lemma 5.3. This extends to completed directions by continuity.
* For any nonnegative masses $m_i$ of sum one, AMVW (7.4) and monotonicity give
$$
                        F\ge4\sum_{i<j}m_i m_j d_{ij}.                       \tag{3}
$$
For two tips and the apex, the price is half the perimeter by the sector comparison of AMVW (8.1). This equality needs no angle restriction. For $\theta_{ij}<\pi$, translate along an interior direction of the sector as in AMVW Lemma 7.3 to obtain a plane containing the images with all distances preserved, then apply the Euclidean theorem and AMVW (8.3). Coincident and opposite rays are immediate.

If two radii are positive, then
$$
              w_i^2+w_j^2+2w_iw_j\cos\theta_{ij}\le w_k^2                  \tag{4}
$$
whenever the weights satisfy the triangle inequalities. For an angle below $\pi$, choose the direction in (2) on the link arc $ij$ given by the unit direction of the weighted vector sum in its flat sector. The two terms give exactly the Euclidean length of the sum and the third can compensate by at most $w_k$. At angle $\pi$ use the triangle inequalities.

## 2. Two estimates in competition

For the upper bound take $c>0$ and **use the larger weight** $b=1-Ac^2$ even when the second local rank is smaller. This only increases the transport bound. We take $A=3$, $c\le1/100$, or more generally $A>5/2$ fixed and $c$ sufficiently small. The three weights form a triangle. Assume for now all radii positive. Set
$$
 R_0=\frac{xy}{x+y},\quad
 \Delta=x+y-d_{12},\quad
 p=-\cos\theta_{13},\quad q=-\cos\theta_{23},\quad S=p+q .
$$
By (4), $p\ge0$, $q\ge-Ac$, and $S\ge0$ (also add the two instances of (2) in directions $e_1,e_2$). Moreover
$$
  d_{12}^2\ge (x+y)^2-\frac{c^2}{b}xy,\qquad
             \Delta\le\frac{c^2 R_0}{b(1+\sqrt{1-c^2/(4b)})}.               \tag{5}
$$

**Distance estimate.** For $0\le t\le 1/2$ put
$$
                 m_1=\tfrac12-\frac{y t}{x+y},\qquad
                 m_2=\tfrac12-\frac{x t}{x+y},\qquad
                 m_3=t .
$$
The distances obey $d_{13}\ge x+pz,\ d_{23}\ge y+qz$. Substitution in (3), with $4m_1m_2\le1$ and $(yp+xq)/(x+y)\le 1$, gives
$$
          F\ge x+y-\Delta-4R_0t^2+2tSz-4t^2z .
$$
Here the choice of the first two masses canceled both terms linear in $tx$ and $ty$. Use $t=Sz/(4(R_0+z))$ to get
$$
                       F\ge x+y-\Delta+\frac{S^2}{4}\frac{z^2}{R_0+z}.    \tag{6}
$$

**Euclidean estimate.** There is a Euclidean model of the three unit directions with the first angle unchanged, with the other two negative dot products $p',q'$ satisfying
$$
                       p'\le p,\qquad q'\le q,\qquad p'+q'\ge0,             \tag{7}
$$
in which half the perimeter at radii $x,y,z$ is at most $F$.

Indeed, at a first angle $\theta=\theta_{12}<\pi$ use the link midpoint model of AMVW Lemma 7.4, taking a limit from regular parameters. Its proof of (7.10)–(7.11) only requires that the third direction stay a positive distance from this part of the arc. This follows from (2), since its cosine to the midpoint is at most $-(1+b)\cos(\theta/2)/c<0$. In the midpoint coordinate frame the first two unit vectors are $(\ell,\pm\sqrt{1-\ell^2},0)$ for $\ell=\cos(\theta/2)$, and the first coordinate of the third vector is the just bounded cosine. Thus the negative dot products sum to a nonnegative number. The other inequalities come from distance contraction. The Euclidean price with the apex retained is at least the half-perimeter after dropping the apex. When the first angle is $\pi$, apply AMVW Lemma 7.3 along $e_1$. The two rays map to a line and the third into a Euclidean half-plane with that boundary, so AMVW Lemma 7.2 gives the conclusion and $p'+q'=0$.

With $M=\max(p,q)$, (7) implies $|p'|,|q'|\le M$. The first moving length in this comparison satisfies
$$
  \sqrt{x^2+2p'xz+z^2}\ \ge\
             x+p'z+\frac{(1-M^2)z^2}{2(x+z)}
$$
by rationalization, and likewise for $y$. Since $1/(x+z)+1/(y+z)\ge1/(R_0+z)$, taking half the perimeter gives
$$
                 F\ge x+y-\frac{\Delta}{2}
                                 +\frac{1-M^2}{4}\frac{z^2}{R_0+z}.       \tag{8}
$$

## 3. Closing the gap

As $M\le S+Ac$, either $S\ge 1/\sqrt2$ or $M\le 1/\sqrt2+Ac$. Thus (6) and (8) imply
$$
          F\ge x+y-\Delta+K\frac{z^2}{R_0+z},\qquad K=\tfrac18-O_A(c).
$$
For $A=3$ and $c\le1/100$ we may take $K=7/60$, by splitting instead at $S=0.69$, so $M\le0.72$ in the second case. For $K>c$, direct minimization in $z$ gives
$$
      K\frac{z^2}{R_0+z}\ge cz-(\sqrt K-\sqrt{K-c})^2 R_0
                             \ge cz-\frac{c^2}{4(K-c)}R_0 .
$$
The loss in (5) is $(1/2+O_A(c^2))c^2 R_0$. The total loss is therefore at most $A c^2 R_0$ for small enough $c$, and for the stated explicit range $0.51+1/(4(7/60-1/100))<3$ suffices. Since $R_0\le y$, this gives $F\ge x+by+cz$.

If $z=0$, the distance $d_{12}$ and (5) suffice when $x,y>0$. If $x=0$ and $y,z>0$, (4) gives $q\ge-Ac$, so the two-tip price is at least $y+(1-Ac)z/2\ge by+cz$. The case $y=0$ works with $p\ge0$. One nonzero radius is immediate, and $c=0$ is just matrix rank. By (1) this proves the upper bound.

## 4. The obstruction from the circumcircle

For rational $1\ge b\ge c>0$ with $b^2+c^2>1$, the triangle $Q_1Q_2Q_3$ with opposite sides $w_i=1,b,c$ is acute. Center its circumcircle of radius $R$ at the origin, so $2R>1$. With positive barycentric coordinates $t_i$ of the origin in this triangle, arrange three Euclidean sites $P_i$ by
$$
                P_{i+2}-P_{i+1}=t_i Q_i
$$
with cyclic subscripts. The edges close since $\sum_i t_i Q_i=0$. At these sites,
$$
     \sum_i w_i |P_i-a|
       \ \ge\ \sum_i(P_i-a)\cdot(Q_{i+1}-Q_{i+2})
       \ =\ \sum_i t_i|Q_i|^2=R^2
$$
for every point $a$, while the half-perimeter is $R/2$. This uses the same force duality as Liu, Lemma 3.2. It generalizes the equilateral lower bound in AMVW Theorem 4.1.

Indeed take the Euclidean spectral space of AMVW Theorem 3.6 and normalize on our three sites by their price $R/2$. Applying AMVW Lemma 3.5 with weights after clearing denominators gives
$$
     \sup_{m,T}\frac{\log_2\widetilde R(T)}m\ \ge\ 2R>1 ,
$$
where $m$ runs through positive multiples of a common denominator and the format is $(2^m,2^{mb},2^{mc})$. More precisely, the same bound holds with asymptotic rank replaced by the value of this single spectral point.

Choose a witness of value above $2^m$. Its powers preserve the strict gap in logarithmic exponent. At the $k$th power, take a direct sum with a tensor of full local ranks in the same format $(2^{km},2^{kmb},2^{kmc})$. Such a tensor attaches to each first index a different pair of the other indices, covering all second and third indices. This is possible since $1\ge b\ge c$ and $1\le b+c$, using cyclic matching to cover the smaller set first. Local ranks now equal twice the three dimensions, and the original tensor power is a restriction, so for large $k$ the asymptotic rank exceeds the new largest local rank. The normalized logarithms of the other ranks tend to $b,c$.

Finally for $A<1/2$ one can take rational $b,c$ strictly between $b^2+c^2=1$ and $b=1-Ac^2$ at arbitrarily small positive $c$, with $b<1$. These strict inequalities survive the last adjustment. This proves the asserted obstruction over every field.
