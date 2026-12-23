# The inverse-order correction to worst-format asymptotic rank

Research manuscript, 13 December 2026.

For a field $k$, let $\sigma_r(k)$ be the supremum over $n\ge2$ and nonzero tensors of format $(n,\ldots,n)$ on $r$ parties of $\log_n\widetilde R(T)$, where $\widetilde R$ denotes asymptotic tensor rank. We resolve the question on the order of the excess in [Huanyi Zhou, Problem 8.3](https://arxiv.org/abs/2611.38525v3).

**Theorem 1.** Uniformly over all fields,
$$
                           \sigma_{2m+1}(k)=m+\Theta(1/m).
$$
The lower estimate is [Zhou, Theorem 5.23], namely $\sigma_{2m+1}(k)\ge m^2/\sqrt{m^2-1/4}$. We prove the upper estimate as part of a statement for arbitrary orders and dimensions.

**Theorem 2.** Given local dimensions $n_i$, put $W=\sum_i\log_2 n_i>0$, $a_i=\log_2(n_i)/W$ and
$$
            \delta=\min_{S}\left|\frac12-\sum_{i\in S}a_i\right|,
                     \qquad K=\tfrac12-\delta .
$$
Over every field the supremum in this format satisfies
$$
                  K\le\sup_T\frac{\log_2\widetilde R(T)}W\le K+C\delta^2
$$
with an absolute constant $C$. The lower bound comes from a full-rank flattening. The upper bound improves the power $4/3$ in [Yilin Liu, Theorem 4.1](https://hexagonmath.org/pdf/2611.00972v1), and the odd examples forbid any higher power.

The new step is to use a thin **three-party format** to control the shape of an arbitrary normalized spectral configuration, even with many parties. A nearly full-price wire confines all other sites to a tube about that wire. Offsets from the endpoints then absorb all but a single site's contribution to the leading correction.

## 1. Actual distance to the long segment

Use the complete CAT(0) spectral space of [Alman, Michałek and Vassilevska Williams, §§2–3](https://hexagonmath.org/pdf/2611.01211v1), with the exact extensions of OpenAI. As in [the companion on unbalanced rank](unbalanced-rank.md), a spectral point on our sites extends without changing any old values. The price of the common binary label on all the original sites is one. Each subset therefore has price at most one and every original distance is at most one. The transport inequality bounds $\log_2\varphi(T)/W$ by
$$
                        H=\inf_Y\sum_i a_i d(Y,X_i)
$$
for the sites $X_i$ of the tensor. Spectral duality permits us to prove the upper estimate separately at each such point.

**Lemma 3 (tube estimate).** Let $A,B,X$ be three original sites, $D=d(A,B)=1-\eta$ and $t=\min(d(X,A),d(X,B))$. Then
$$
                          d(X,[A,B])\le C_0\sqrt{\eta t}                     \tag{1}
$$
with $C_0=100$.

**Proof.** Orient the pair so that $t=d(X,B)$. If $t\le 10^4\eta$, the endpoint $B$ suffices. Otherwise take $c=\sqrt{\eta/t}$ when $\eta>0$. We use the following intermediate conclusion from the proof of [the companion, Theorem 1](unbalanced-rank.md), for each $0<c\le1/100$,
$$
       \min_Y\{d(A,Y)+(1-3c^2)d(B,Y)+c\,d(X,Y)\}\le1.                       \tag{2}
$$
Indeed that proof bounds the weighted median by the diagonal price on these three sites. It applies directly in the given complete space, since restricting to the triple leaves the geometry available and the price is at most one. At zero triple price all sites coincide.

At a minimizer put $p=d(A,Y)$, $q=d(B,Y)$ and $r=d(X,Y)$. Using $q\le t+r$ in (2),
$$
                0\le p+q-D\le\eta+3c^2t-c(1-3c)r.
$$
Consequently $r\le5\sqrt{\eta t}$, $q\le1.05t$ and $p+q-D\le4\eta$. The point $Z$ at fraction $p/(p+q)$ along $[A,B]$ satisfies, by squared-distance convexity,
$$
             d(Y,Z)^2\le \frac{pq}{(p+q)^2}((p+q)^2-D^2)
                               \le 2q(p+q-D)\le9\eta t .
$$
This proves (1). At $\eta=0$ let $c\downarrow0$ in the same inequalities, giving $r\to0$ and $p+q-D\to0$. $\square$

It matters that (1) is an estimate in the original CAT(0) geometry. Replacing the triangle by the Euclidean triangle of its three side lengths would permit more height.

## 2. Absorbing the nonmedian sites

Choose $A,B$ to be a diametral pair among the original sites, again with $D=1-\eta$. We recall the elementary bound
$$
                        H^2\le\sum_{i<j}a_i a_j d(X_i,X_j)^2\le D/4 .        \tag{3}
$$
For the first inequality minimize $V(Y)=\sum_i a_i d(Y,X_i)^2$ at its barycenter $b$. Squared-distance convexity gives existence by the Cauchy property of minimizing sequences, and $V(Y)\ge V(b)+d(Y,b)^2$ by testing the segment from $b$ to $Y$. Average this at the $X_i$ and use $H^2\le V(b)$. For the second inequality use the all-orders wire inequality [Liu, (8)] and $d_{ij}^2\le Dd_{ij}$.

We can assume $\delta$ and $\eta$ are sufficiently small absolute constants or smaller. Indeed if $\delta$ is bounded below the result follows from (3) by increasing $C$, and if $H>K$ then (3) gives $\eta\le4\delta$.

Parameterize $[A,B]$ by distance from $A$. For each $X_i$ choose a closest point on the segment, of parameter $s_i$, and write $h_i$ for its distance from $X_i$. For a site $X$ abbreviate the data by $s,h,p=d(X,A),q=d(X,B)$. Thus $h\le C_0\sqrt{\eta\min(p,q)}$. Put $L=32 C_0^4$.

For $u\in[L\eta,D-L\eta]$, denote the corresponding point by $P_u$. We claim
$$
             s\le u\quad\Longrightarrow\quad d(X,P_u)\le u+\eta/4 .           \tag{4}
$$
If $h\le s$, the triangle inequality gives $d(X,P_u)\le h+u-s\le u$. Otherwise $p\le s+h<2h\le2C_0\sqrt{\eta p}$, so $p<4C_0^2\eta$. By squared-distance convexity and $q\le D$,
$$
       d(X,P_u)^2\le (1-u/D)p^2+(u/D)q^2-u(D-u)\le u^2+p^2 .
$$
The excess over $u$ is at most $p^2/(2u)\le\eta/4$. The analogous statement to the right follows by reflection.

Sort the sites by $s_i$. Their consecutive masses $a_i$ divide the unit interval into cells. If $\delta>0$, one cell contains $[K,1-K]$, since no cumulative weight is strictly between these endpoints. Let $X_*$ denote its site, $s_*$ its parameter. At $\delta=0$ choose a median site in the same way. Split masses at $K$ and $1-K$, so the left and right groups each have mass $K$, and the remaining mass $2\delta$ belongs entirely to $X_*$. Clamp $s_*$ to $[L\eta,D-L\eta]$ to obtain $u$.

Every site in the left group costs at most $u+\eta/4$ at $P_u$. This is (4) unless $s>u$, in which case $u=D-L\eta$ and the distance is at most $C_0\sqrt\eta+L\eta\le u$ for sufficiently small $\eta$. Similarly the right group costs at most $D-u+\eta/4$ per unit mass. The site $X_*$ costs at most $C_0\sqrt\eta+L\eta$. We conclude
$$
        H\le K(D+\eta/2)+2\delta(C_0\sqrt\eta+L\eta)
             \le K-\tfrac12K\eta+O(\delta\sqrt\eta)\le K+O(\delta^2).
$$
This proves Theorem 2. For $2m+1$ equal dimensions, $\delta=1/(4m+2)$, which proves the upper bound of Theorem 1.

## 3. Reducing the next constant to three parties

Write
$$
       \tau_m(k)=\sup_{n\ge 2}\sup_{T\in k^{n^m}\otimes k^{n^m}\otimes k^n}
                                     \log_n \widetilde R(T).
$$
The next assertion reduces the leading correction, including its constant, to a weighted triangle problem.

**Theorem 4.** Uniformly over fields,
$$
                          \tau_m(k)\le\sigma_{2m+1}(k)
                                      \le\tau_m(k)+O(m^{-2}).                 \tag{5}
$$

**Proof.** The lower bound follows by splitting the two large local factors. Grouping back can only decrease rank and commutes with powers up to local isomorphism. The three-site calculation of Zhou, Theorem 5.23 with weights $m,m,1$, gives $\tau_m(k)\ge m^2/\sqrt{m^2-1/4}$ by AMVW Lemma 3.5. Equivalently apply the circumcircle argument in [§4 of the companion](unbalanced-rank.md) with $b=1$, $c=1/m$, using the actual spectral value before the direct-sum adjustment.

In the upper bound write $H'$ for the minimum of the unweighted sum of $2m+1$ distances. We need only consider
$$
                               H'\ge m+1/(9m).
$$
In the notation of §2 this is $H'=(2m+1)H$. There are $m$ sites on each side of one median site $X_*$. Use the sharper term $C_0\sqrt{\eta t_*}$ of (1) for this site, where $t_*=\min(d(X_*,A),d(X_*,B))$. Then
$$
                    H'\le m-m\eta/2+C_0\sqrt{\eta t_*}+L\eta .
$$
For large $m$ it follows first that $\eta=O(1/m^2)$ and then that $t_*$ is bounded below by an absolute positive constant. Thus $P=P_{s_*}$ stays a bounded distance away from both endpoints. Put $h_*=d(P,X_*)=O(1/m)$.

Let $Y$ minimize
$$
                 m\,d(Y,A)+m\,d(Y,B)+d(Y,X_*).
$$
Comparison with $P$ gives $d(Y,X_*)\le h_*$ and $d(Y,P)\le2h_*$. We show for every left site $X$ that
$$
                         d(X,Y)\le d(A,Y)+O(m^{-3}).                          \tag{6}
$$
As in §2 write $p=d(X,A)$, $s\le s_*$ for its projection parameter and $h\le C_0\sqrt{\eta p}$ for the projection distance. Set $u=s_*$. We use the CAT(0) quadrilateral inequality in the form
$$
       d(X,Y)^2-d(A,Y)^2\le d(X,P)^2-u^2+2p\,d(Y,P).
$$
For completeness, the usual four-point inequality obtained by applying squared-distance convexity at a diagonal midpoint bounds the mixed difference on the left after subtracting $d(X,P)^2-u^2$ by $p^2+d(Y,P)^2$. Subdivide the segments $XA$ and $YP$ into $j$ and $\ell$ equal pieces. The mixed differences telescope over their grid, giving the bound $(\ell/j)p^2+(j/\ell)d(Y,P)^2$. Optimizing over positive rational ratios yields the displayed form.

If $p\ge16C_0^2\eta$ then $h\le p/4$, so
$$
                 d(X,P)\le u-s+h\le u-p+2h\le u-p/2 .
$$
Thus $d(X,P)^2-u^2\le-up/2$, absorbing the mixed term for large $m$. If $p<16C_0^2\eta$, use $d(X,P)^2-u^2\le p^2$ as in (4), and the right side of the quadrilateral bound is $O(m^{-3})$. Since $d(A,Y)$ is bounded below, this proves (6).

Apply (6) also from the right and sum. The weighted minimum at $A,B,X_*$ is at most $\tau_m(k)$ by AMVW Lemma 3.5 and normalization by the triple price, which is at most one. Thus $H'\le\tau_m(k)+O(m^{-2})$, as claimed. $\square$

## 4. Stabilization with an external matrix

Let $T$ be any nonzero fixed tensor on at least two parties, with local ranks $r_i$, maximum bipartition flattening rank $M$ and $B_0=\sum_i\log_2 r_i$. Let $E_q$ be a rank-$q$ matrix on two **new** parties. The tube estimate improves the rate of [Liu, Theorem 5.1] as well. For $q\ge2$,
$$
             0\le\log_2\frac{\widetilde R(T\otimes E_q)}{qM}
                           \le \frac{C_0^2 B_0^2}{4\log_2(qM)}.             \tag{7}
$$

Indeed a cut attaining $M$ and separating the two new parties gives the lower bound. At any spectral point, write $1-\eta$ for the distance of the new pair. Order the old sites by their projections to this segment, of length $1-\eta$. At these projected sites we can realize $T$ by wires of dimensions at most $M$ along the path in that order. To see this, let $U_j$ be the column space of the flattening onto the first $j$ legs, with $U_0=k$ and $U_r=kT$ at the last of the $r$ legs. The inclusions $U_j\subseteq U_{j-1}\otimes V_j$ give local coefficients of a chain contraction with bond dimensions $\dim U_j$. The product of the wires restricts to this contraction. Therefore the log price is at most $(1-\eta)\log_2 M$. Moving the legs back adds at most $C_0 B_0\sqrt\eta$ by (1) and transport on the local supports. Adding the matrix wire price and subtracting $\log_2(qM)$ gives
$$
                      C_0 B_0\sqrt\eta-\eta\log_2(qM).
$$
Its maximum gives (7) by spectral duality.

This order in $\log q$ is sharp, even for a fixed three-tensor. Take $T$ to be the $2$ by $2$ matrix multiplication tensor, hence $M=4$. Group the two added parties into two distinct original parties. This gives the triangle with edge dimensions $2q,2,2$. Its log asymptotic rank, by the exact rectangular exponent formula of Uznański, Amanov–van den Berg–Zuiddam and Vassilevska Williams as recorded in [Zhou, (22) and Lemma 4.17](https://arxiv.org/abs/2611.38525v3), is
$$
      \Psi(1+\log_2q,1,1)=\log_2 q+2+\frac{1}{4(1+\log_2 q)}.
$$
Grouping cannot increase rank, so the final term lower bounds the stabilization error in (7). This example also shows why exact finite stabilization cannot be universal.
