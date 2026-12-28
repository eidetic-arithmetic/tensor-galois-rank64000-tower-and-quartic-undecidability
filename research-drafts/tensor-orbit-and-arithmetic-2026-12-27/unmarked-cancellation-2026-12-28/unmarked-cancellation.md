# Cancelling an unmarked tensor factor with radical

**Jason Gray and Nick Etz** · Research draft with assistance from Codex and GPT-6 Luna readers.

All algebras here are nonzero, finite dimensional, associative and unital over $k$. Isomorphisms are $k$-algebra isomorphisms. By [invertible-slice normalization](Tensor-Corners.tex#L74-L90) they are equivalent to isomorphisms of ordered multiplication tensors with independently based sites. This time we forget both factor axes after forming the product. We allow the isomorphism type of that whole product as observation. This is stronger than the numerical corner counts. Those counts discard every nilpotent ideal.

## Results

**Theorem 1.** If $A\otimes C\simeq B\otimes C$, then $A_{\bar k}\simeq B_{\bar k}$ for an algebraic closure $\bar k$. In particular every multiplier cancels over an algebraically closed field. Over a finite field, cancellation already holds over $k$ if $C$ has a representation over $k$ of dimension equal to its least geometric simple dimension. This includes all $C$ with split semisimple quotient.

**Theorem 2.** Over any field, finite-dimensional local algebras with residue field $k$ factor uniquely as tensor products of tensor-indecomposable such algebras, up to order and isomorphism. In particular cancellation holds over $k$ for $A,B,C$ each a finite direct product of such local algebras. This allows noncommutative radical multiplication and arbitrary characteristic.

Consequently, in these ranges even the comparison
$$
 A\otimes A^{\mathrm{op}}\simeq B\otimes A^{\mathrm{op}}
$$
suffices to infer $A\simeq B$ over the stated field. Taking the opposite of the supplied mixed product gives the right-hand side. No map in this comparison has to respect the displayed factors. The three products of the [corner question](Tensor-Corners.tex#L74-L116) provide precisely the necessary comparisons if available as unmarked objects. In the finite-field criterion one can use either factor satisfying the hypothesis, by using its self-product.

**Theorem 3 below** gives a ground-field comparison using all three products, for blocks with central simple quotients over centrally embedded finite separable fields. Even among arbitrary inputs these blocks are recovered with multiplicities.

**[Theorem 4](unmarked-cancellation.md#a-universal-test-on-one-unmarked-enriched-product)** resolves the enriched unital comparison over every field. Replace each input by an algebra of dimension twice its dimension plus one, form one mixed product, forget both axes and read one simultaneous subspace test.

## Counting maps into a matrix amplification

Assume first that $k$ is finite. Let $d$ be the least dimension of a simple module of $C_{\bar k}$. For any target $T$ put $R=M_d(T)$. All homomorphisms are unital and $k$-linear. For $\rho:C\to R$ let $Z_\rho$ be its commutant in $R$. Then
$$
 \dim_k Z_\rho\le\dim_k T,\qquad
 \dim_k Z_\rho=\dim_k T\ \Longrightarrow\ Z_\rho\simeq T. \tag{1}
$$

To prove this, use Wedderburn–Malcev over the perfect field $k$ to choose a copy of $C/\operatorname{rad} C$ inside $C$. By the finite division ring theorem it is a product of $M_{n_i}(k_i)$ with $k_i/k$ finite and $n_i\ge d$. Restrict to the unital subalgebra $\prod_i M_{n_i}(k)$. Write $e_{ia}$ for the images of its diagonal matrix units, allowing entire blocks to vanish. Set $r_{ij}=\dim e_{i1}R e_{j1}$. Matrix units identify all corners in the same block pair. Thus
$$
 d^2\dim T=\sum_{i,j} n_i n_j r_{ij},\qquad
 \dim Z_\rho\le \sum_i r_{ii}.
$$
Indeed commuting with block identities removes off-block entries, and commuting with the remaining units determines a block by one diagonal corner, which can be arbitrary for that smaller commutant. This gives the inequality. Equality forces all active blocks to have $n_i=d$, all off-block corners to vanish, and the smaller commutant to equal $Z_\rho$. The sums of the corresponding units in the active blocks now form one unital system of $d$-by-$d$ matrix units. Its commutant is still $Z_\rho$ since there are no off-block corners. Hence $R\simeq M_d(Z_\rho)$.

For finite-dimensional algebras, $M_d(U)\simeq M_d(T)$ implies $U\simeq T$ over $k$. In fact the two matrix unit systems split the right regular $R$-module into $d$ copies each of two right ideals. Krull–Schmidt gives isomorphic summands, and taking their endomorphism rings gives the two corners. This proves (1).

Put $h_X(T)=|\operatorname{Hom}(X,T)|$. Commuting images give the exact identity
$$
 h_{X\otimes C}(M_d(T))=\sum_{\rho:C\to M_d(T)} h_X(Z_\rho).
$$
The coefficient of $h_X(T)$ is positive. Compose a dimension-$d$ representation of $C$ with the scalar inclusion into $M_d(T)$. Its commutant contains a copy of $T$ and hence has equality in (1). All remaining terms have strictly smaller target dimension or the same isomorphism type. Induction from dimension one therefore gives $h_A(T)=h_B(T)$ for every $T$ if the products agree.

For completeness the number of maps onto $T$ is $h_X(T)$ minus the sum of the numbers onto its actual proper unital subalgebras, by partitioning each map by image. Induction gives equal surjection counts. Use $T=A$ and the identity of $A$ to obtain a surjection $B\to A$. Dimensions agree by the original product isomorphism, so this is an isomorphism.

## Specialization

Over an algebraically closed field choose bases for all algebras and a product isomorphism with its inverse. Include a basis of $\operatorname{rad} C$ and matrix units of a complementary split semisimple subalgebra. Take the finitely generated subring over the prime ring generated by all multiplication, identity and map coefficients, including the changes of basis and their inverses. In the adapted basis the radical span is a nilpotent ideal, and the complementary basis has the fixed product-of-matrices table. These facts are polynomial identities that survive every specialization.

If $A$ and $B$ were nonisomorphic, the polynomials for an isomorphism and its inverse would have no common zero. By the weak Nullstellensatz a finite polynomial combination is one. Adjoin the coefficients of this certificate to the subring. At a maximal ideal its residue field is finite by the field form of Zariski's lemma for finite type rings over $\mathbb Z$ or a prime field. Reduction gives the product isomorphism and a multiplier with split semisimple quotient, while the certificate still excludes isomorphism of the two factors. This contradicts the finite-field result. Extending an arbitrary ground field to its algebraic closure first proves Theorem 1. $\square$

## A splitting lemma for local algebras

For the rest of the proof all local algebras have residue $k$. They have a unique augmentation to $k$ and nilpotent augmentation ideal $I_X$. Their tensor product is again of this kind since its augmentation ideal is the sum of the two commuting nilpotent ideals extended from the factors. Write $V_X=I_X/I_X^2$. This space takes tensor products to direct sums. An augmented map surjective on $V$ is surjective, by successive lifting modulo powers of the nilpotent ideal. All projection maps to tensor factors use the augmentation of the other factor.

Suppose the same algebra has two decompositions
$$
 R=X\otimes Y=U\otimes W.
$$
Write $p_X,p_U$ and so on for their projections and view the factors as subalgebras of $R$. Define endomorphisms of $X$ by
$$
 f=p_X p_U|_X,\qquad g=p_X p_W|_X .
$$
Their images commute. On $V_X$ the induced maps $F,G$ satisfy $F+G=1$ by the direct sum description. There is in addition a genuine algebra map
$$
 \theta:X\hookrightarrow U\otimes W
 \xrightarrow{(p_X|_U)\otimes(p_X|_W)} X\otimes X
$$
whose projections are $f,g$. The existence of this lift is essential.

**Lemma.** For $N$ sufficiently large put $S=f^N(X)$, $S^+=S\cap I_X$ and $T=X/(XS^+X)$. Then $X\simeq S\otimes T$.

**Proof.** The map $f$ acts invertibly on the stabilized image. The map $e=(f^N|_S)^{-1}f^N:X\to S$ retracts it, so $V_S$ injects into $V_X$ as $\operatorname{im} F^N$. Write $V_X=V_S\oplus V_0$ with $V_0=\ker F^N$ by Fitting decomposition. Then $V_T=V_X/V_S$ since the image of the ideal generated by $S^+$ modulo $I_X^2$ is precisely $V_S$. On $V_0$ the map $G=1-F$ is invertible, and $G$ preserves $V_S$.

Compose $\theta$ with $e$ in the first slot and the quotient map to $T$ in the second. On $V_S$ the first component is invertible and the second zero. On $V_0$ the second is an isomorphism onto $V_T$. Thus $X\to S\otimes T$ is surjective.

For the reverse dimension inequality, $S$ and $g(X)$ together generate $X$, as their images span $V_X$. They commute since $S\subset f(X)$. This implies $XS^+X=S^+ X$. In particular the left $S$-module $X$ is generated by lifts of a $k$-basis of $T$, by iterating $X=\operatorname{span}_k\{\text{lifts}\}+S^+X$ and using nilpotence. Thus $\dim X\le\dim S\dim T$, proving the lemma. $\square$

## Extracting one factor with its complement

Assume $X$ is tensor-indecomposable and $X\ne k$. The lemma gives either $f$ invertible or $S=k$. In the latter case $F$ is nilpotent and $G=1-F$ invertible, so $g$ is invertible. Interchange $U,W$ if needed to have $f$ invertible.

Put $i=p_U|_X$ and $j=p_X|_U$. Since $ji=f$ is invertible, $i$ embeds $X$ into $U$ and $j$ is onto. Apply the lemma with $U$ in the role of $X$ and the first and second decompositions interchanged. The relevant endomorphism $ij$ has stable image $i(X)$. Hence
$$
 U\simeq X\otimes U',\qquad U'=U/(U i(I_X)U).
$$
We also have $Y\simeq U'\otimes W$. In fact the quotient $R\to U'\otimes W$ induces on $V_R$ the quotient by the image of $V_X$ under $p_U$. That image is complementary to $V_Y$, since its projection back to $V_X$ is $F$, an isomorphism. Therefore the restriction to $Y$ surjects and equality of dimensions makes it an isomorphism.

Now induct on dimension to compare two decompositions into indecomposables. Existence follows by decreasing dimensions. Split off one indecomposable $X$ on the first side. If the second side has at least two factors, split it into nonempty groups $U,W$. The argument puts $X$ in one of the groups, say $U$, with complementary group $U'$. Apply the inductive uniqueness to $U$ and then to $Y\simeq U'\otimes W$. If the second side consists of just one indecomposable the claim is immediate. This proves uniqueness.

Finally a direct product of such local algebras is determined by its multiset of primitive central blocks. Assign one indeterminate to each nontrivial tensor-indecomposable local type. Each block represents a monomial with $k$ represented by one, and the product algebra represents the sum of the monomials. Tensoring multiplies these polynomials by distributivity. The integral polynomial ring has no zero divisors. This proves the direct-product assertion of Theorem 2. $\square$

## Descent by keeping the local factors in the Brauer marks

There is a larger ground-field result if we use all three products. A block means the summand of a primitive central idempotent. Call a block $R$ eligible here if there is a finite separable field $E/k$ contained in its center for which $R/\operatorname{rad}R$ is central simple over $E$. This includes all blocks with central simple quotient over $k$, such as arbitrary nilpotent extensions of nonsplit central division algebras. The central embedding condition matters when $E\ne k$.

**Theorem 3.** For arbitrary $k$, suppose the three unmarked products
$$
 A\otimes A^{\rm op},\qquad B\otimes B^{\rm op},\qquad A\otimes B^{\rm op}
$$
are mutually isomorphic. Then the multisets of eligible blocks of $A$ and $B$ coincide over $k$, with their full multiplication. In particular they determine the comparison if all blocks on one side are eligible.

The argument combines Theorem 2 with [field and Brauer marks](Tensor-Marks.tex#L73-L99) and the [character polynomials](Tensor-Witnesses.tex#L84-L103). The extra variables represent local algebras, including their radical products. The fields used in the proof are not required as part of the observation.

**A multiplicative record over a field $F$.** Work first with arbitrary $F$-algebras. Retain only blocks $R$ with central simple quotient $D$ over $F$. By Wedderburn–Malcev choose a lift of $D$. Then
$$
 R\simeq D\otimes_F L,\qquad L=C_R(D).
$$
Indeed $D\otimes D^{\rm op}=\operatorname{End}_F(D)$ acts on $R$ by left and right multiplication. Its module decomposition into copies of $D$ identifies the multiplicity space with the centralizer by evaluation at one. The multiplication map is therefore a linear isomorphism and is multiplicative. Reduction sends $L$ onto $F$ with nilpotent kernel, so $L$ is local with residue $F$. Conjugacy of the lifts makes its type intrinsic.

Record this block by the monomial for $L$ from Theorem 2 times the prime-factor monomial for $\deg D$ in a separate set of variables, times the group element $[D]$ in $\operatorname{Br}(F)$. Sum over retained blocks, calling the result $P_F$. The degree and Brauer class determine $D$, so coefficients recover the retained block multiset.

This record is multiplicative even in the presence of omitted blocks. Two retained blocks multiply to a retained block with the prescribed monomial and group element, by the nilpotent radical sum and tensoring central simple quotients. Conversely, suppose a block of $R\otimes_F S$ for two blocks $R,S$ has central simple quotient over $F$. Mapping the two centers to the center of this quotient gives unital maps to $F$. Thus both local centers have residue $F$. Their tensor product is local and equals the center of $R\otimes S$, by taking commutants of each factor in turn. So the entire product is one block. Its quotient onto the tensor product of the two respective semisimple quotients has nilpotent kernel, but this alone would not guarantee that the target is semisimple. Instead map $R$ and $S$ to the central simple quotient of the product. Each image is a nonzero semisimple quotient since the extended radicals are nilpotent ideals. The images commute and generate, hence their centers are scalar. Both images are central simple. To see that no simple factors were lost, the kernel on $R$ is its radical since the intersection of the nilpotent product radical with $R$ is a nilpotent ideal. The same holds for $S$. Thus both original blocks were retained.

**Taking the difference.** Apply the record to the scalar extensions to $F$ of the three products, and also to the opposite of the mixed product. For $X=P_F(A_F)-P_F(B_F)$ we have $XX^*=0$, where the involution inverts the Brauer classes and permutes the local variables by taking opposites. Restrict to the finite abelian group generated by the classes present, using torsion of the Brauer group. Evaluate its group symbols by any complex character. The second factor becomes the complex conjugate of the first polynomial with its local variables permuted. A polynomial ring over the complex numbers is a domain. Thus every character gives the zero polynomial for $X$ and Fourier inversion gives $X=0$.

**Recovering the original blocks.** Now vary $F$ over finite separable extensions of $k$. In any original block $R$ the center is local with residue a finite extension $K/k$. Its maximal separable subfield $E$ lifts uniquely into the center by separability and nilpotence. The extension $K/E$ is purely inseparable. Write $E\otimes_k F$ as a product of fields $H$. The resulting factors $R\otimes_E H$ are exactly the blocks of $R_F$. Their centers are local since, modulo a nilpotent ideal, each is $K\otimes_E H$, a field by pure inseparability and separability. Such a block can be retained only if $H=F$. In that case it is retained precisely when the original semisimple quotient is central simple over $E$. Indeed radicals commute with finite separable scalar extension, centers commute with extension, and central simplicity ascends and descends. Thus ineligible blocks never contribute. An eligible block contributes once along each embedding $E\hookrightarrow_k F$.

If the eligible multisets differ, cancel common terms and choose a surviving block of least $[E:k]$. Set $F=E$. Larger fields cannot embed, and among fields of equal degree only isomorphic fields contribute. Every contribution from this degree, viewed by restriction of scalars back to $k$, is the original block, since each embedding is then an isomorphism. Distinct surviving types cannot cancel. This contradicts equality of the two records. Finally if all blocks on one side are eligible, equality of total dimensions leaves no room for other blocks on the second side. This proves Theorem 3. $\square$

## A universal test on one unmarked enriched product

There is a way to remove the axes in the enriched comparison over **every** field. It changes what we tensor. The observation below uses subspaces, products, and simultaneous matrix ranks in just one unmarked algebra. The price is a functorial enlargement before taking the product. It requires neither product isomorphism types as readings nor choices of isomorphisms between the two inputs.

Given the normalized unital input $A$ form
$$
 H(A)= k1\ \oplus\ A t\ \oplus\ A t^2,
 \qquad (a t)(b t)=(ab)t^2.
$$
All products of positive degrees totaling more than two vanish. This is a subalgebra of $A[t]/(t^3)$, using scalar constants. Different normalizations give isomorphic results. Use one mixed product
$$
 R=H(A)\otimes H(B)^{\rm op}
$$
and forget both axes, the grading and the construction maps. If desired normalize the resulting ordered multiplication tensor again. Its dimension is $(1+2\dim A)(1+2\dim B)$.

**Theorem 4.** The following single Boolean test on $R$ accepts exactly when $A\simeq B$ over $k$.

Require $\dim R=d^2$ with $d>1$. Search simultaneously for two $d$-planes $P,Q\subset R$ and a $d$-plane $L\subset R^*$ satisfying all of the following.

1. Both $P,Q$ contain the identity and are closed under multiplication. They commute elementwise.
2. Multiplication on $P\otimes Q$ has rank $d^2$ in $R$.
3. Stack the output slices for $L$ into the map
$$
 F_L(y)(x)(\lambda)=\lambda(xy),\qquad x,y\in R,\quad\lambda\in L .
$$
Require $\operatorname{rank} F_L=\operatorname{rank}(F_L|_P)=\operatorname{rank}(F_L|_Q)=d$.

All the conditions in the first step are incidence or rank-zero tests, using the quotient by each subspace for closure and the difference of the two input orders for commutation. Testing existence over $k$ is the observation. As in the original cut model this does not assert an efficient search procedure over arbitrary fields.

**Proof.** First $H(A)$ is a split local algebra with radical $J=At\oplus At^2$, $J^2=At^2$ and $J^3=0$. Here $A^2=A$ uses the unit. Its intrinsic product
$$
 J/J^2\times J/J^2\longrightarrow J^2
$$
is the original ordered multiplication tensor, so any isomorphism of the enlarged algebras gives an isomorphism of the original inputs by invertible-slice normalization. Also $H(A^{\rm op})\simeq H(A)^{\rm op}$.

Next $H(A)$ is tensor-indecomposable among split local algebras. In a decomposition with two nontrivial factors the radicals of both must have square zero. Otherwise the square of one tensored with the other radical contradicts $J^3=0$. Calling the radical spaces $U,V$, the intrinsic product would then be
$$
 ((u,v),(u',v'))\longmapsto u\otimes v'+u'\otimes v.
$$
No left slice of this map is invertible. Every nonzero $(u,v)$ kills the nonzero vector $(u,-v)$, also in characteristic two. But the original tensor has an invertible slice at its unit.

Conditions 1 and 2 identify $R$ with $P\otimes Q$. Both subalgebras are split local by restriction of the augmentation of $R$, whose kernel is nilpotent. Since their dimensions exceed one, Theorem 2 implies that $P,Q$ are precisely $H(A),H(B)^{\rm op}$ in some order up to isomorphism. This is where the absence of supplied axes is paid for.

Finally condition 3 holds precisely when $P\simeq Q^{\rm op}$, by the [common quotient theorem](quotient-cuts.md#the-common-quotient-theorem). Directly, $\ker F_L$ is a left ideal. In the left module $R/\ker F_L$ the class of one generates freely over each of $P,Q$, by the three ranks and equal dimensions. The second regular action thus identifies $Q$ with the endomorphism algebra of the first regular module, namely $P^{\rm op}$. Conversely an isomorphism $Q\simeq P^{\rm op}$ makes $P$ a commuting left-right module with common cyclic vector one. Take $L$ to be the annihilator of the kernel of the resulting map $R\to P$ evaluating at one. Since this kernel is a left ideal, it is exactly $\ker F_L$. All three ranks equal $d$.

Hence acceptance forces $H(A)\simeq H(B)$ in either ordering and recovers $A\simeq B$. Conversely use the original factor subalgebras and the last construction whenever $A\simeq B$. $\square$

The enrichment is essential to the scope of this answer. The test applies to the ordered unital tensor inputs in the starting problem. It does not claim that the original idempotent corner counts see radicals. Without a unit promise and with independently changed sites, even the input tensor can lose isomorphism information, as the [three-dimensional example](quotient-cuts.md#the-nonunital-boundary) shows.

## Remaining descent question

The comparison for blocks whose radical connects multiple simple factors, or whose central residue is inseparable, is still open here over a general field. Arbitrary single multipliers cannot always cancel. For instance over the reals a quaternion division algebra and a split matrix algebra of degree two become isomorphic after tensoring with the complex numbers. Theorem 3 uses the self-products as well. The [simultaneous rank test](quotient-cuts.md#the-common-quotient-theorem) handles arbitrary unital inputs when the two axes are retained.
