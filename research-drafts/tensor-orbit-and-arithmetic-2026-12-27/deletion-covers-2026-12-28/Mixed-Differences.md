# A finite difference test for product comparisons

Jason Gray and Nick Etz · Mathematical research and drafting assistance by OpenAI Codex and GPT-6.3 Astra

## What the test decides

Use the [local comparison](projection-sections.tex#L14) on participating
alphabets, with all arguments available. Take $m\ge2$ arguments and
assume each pair projection of the multiplier relation $P$ has connected
support. There is **no primitivity or scalar dimension requirement** in
the following case:

*If $P$ is a coset of a subgroup of a product of finite
groups and has distinct full rows at every argument, every argument
receives a discrete mark.* In particular this applies to arbitrary
vector-valued affine codes, including codes over different coordinate
spaces. The conclusion is about the whole letter at each argument.
There is no hypothesis of linearity, or even a group structure, on
the states or on the transitions.

In [the criterion on three readings](behavior-tests.tex#L151) one
may thus allow arbitrarily many distinct nonconstant readings at
each star, provided their relation has this form with connected
pair projections and distinct full rows. As there, take one copy
of each reading, retain the hypotheses on the two supports and
use the [decision theorem](behavior-tests.tex#L88). The same test
on participating indexed letters gives both marks at an eligible
argument under the hypotheses of that theorem.

The proof below gives a more general test using groups of records.
It works even if the output maps on letters are singular. In
particular one must not cancel such maps by composition.

## A group test on the possible next functions

Write the transition at argument $i$ on either starting side as
$$
 (a,x)\longmapsto (f_{i,x}(a),g_{i,a}(x)).
$$
The coordinate bijections take $P\times Q^-$ onto $P\times Q^+$,
and the opposite transitions are their inverses. On each side
list a relation $H$ containing all possible tuples $(f_{i,x_i})_i$
for $(x_i)_i\in Q$ on that side. One may always use all tuples of
self-maps carrying $P$ into $P$. One may retain only label-preserving
tuples when applicable, or use the
[section restrictions](projection-sections.tex#L79) by testing
every surviving candidate for the actual relation.

Here is the sufficient condition at a chosen $j$. For each side
there are group-valued encodings $b_i$ of the entries in the
corresponding $H$, injective at $j$, such that the subgroup
$$
 D=\langle (b_i(h_i))_i:h\in H\rangle \ \le\ \prod_i G_i
$$
meets the $j$ factor trivially. The encodings at all other arguments
may lose information. Different tests may be used for different $j$.
Given finite groups and encodings this is a finite check. A fixed
finite menu of target groups gives a finite search by enumeration.
The prescribed word argument below decides whether any such groups exist.

For a coset multiplier translate the participating alphabets by one
tuple of $P$, so that the resulting relation is a subgroup $P_0$.
Encode a function by its whole table in the additive group of
functions on the coordinate alphabet with values in that coordinate
group, using the translated coordinates. The tuples of maps carrying
$P_0$ into itself form a subgroup under pointwise addition. A member
supported at $j$ takes each input in $P_0$ to an element supported
at $j$. No such nonzero element exists: translation by it would give
identical rows for two letters. Every letter participates, so the
member is zero. This proves the stated group condition simultaneously
at every argument. The same reasoning works with pointwise products
for a subgroup of a product of finite groups, and after translating
a left coset.

Another instance occurs if all possible functions on each side are
permutations and the full rows are distinct. Use the permutation
groups under composition. Each tuple preserves $P$ onto itself
by finiteness. An automorphism supported at one argument permutes
only equal rows, so is trivial. The same applies with labels if
all tuples preserve labels and labelled rows are distinct.

## Successive differences

Fix $j$, write $d=m-1$, and choose a starting side. For any two
states $x,x'$ at $j$ and any length $n$, let $x(w),x'(w)$ be their
endpoints after the same local input word $w$. On the ending side
form the discrepancy
$$
 h(w)= b_j(f_{j,x(w)})^{-1} b_j(f_{j,x'(w)}).
$$
It is the identity precisely for equal next functions.

**Difference lemma.** For any $d$ disjoint nonempty blocks of
positions, replacing, in turn, the contents of each block by two
fixed alternatives and taking the left quotient of the resulting
values gives the constant identity after $d$ operations. The
remaining positions may be fixed arbitrarily. Blocks here need not
be intervals. A difference of a function $u$ in block $B$ means
$u(\ldots,s,\ldots)^{-1}u(\ldots,t,\ldots)$ as a function of the
remaining positions. The assertion holds in every specified order.

To prove this, complete $x,x'$ independently to tuples of $Q$.
Run both from these tuples on a word of tuples of $P$. The tuple
of discrepancies belongs to $D$ and each entry depends only on
the input word at its own argument. Assign the other $d$ arguments
bijectively to the blocks. Suppose first that in the block assigned
to $i$ the two $j$-words have a common neighbouring $i$-word
in the pair projection. Choose completions of the two alternatives
to $P$ slot by slot with the $i$-word identical. These choices are
independent across the blocks. Every successive difference remains
in $D$. At the operation for $i$ its entry becomes the identity
and stays so. Thus only $j$ can survive, proving the assertion in
this case.

For arbitrary alternatives, the graph of words joined by a common
neighbouring $i$-word is connected. Change one letter at a time
along the connected pair projection, holding the others fixed.
Perform the differences in the prescribed order. At each stage
maintain a $D$-valued function of the still free **tuple** slots,
whose $j$ entry is exactly the desired partial difference, with
all entries still depending only on their own local words and
all previously eliminated entries trivial. For the next block,
take the differences for each consecutive pair on a connecting
path, completing that pair as above. Multiply the resulting
$D$-valued functions pointwise in path order. At $j$ the product
telescopes. At the newly assigned argument every factor is trivial.
This preserves the induction without requiring any common
completion at an intermediate path vertex. At the end use the
trivial intersection with the $j$ factor.

## Bounding memory by returns

We use the following elementary consequence of vanishing differences.
Suppose a group-valued function of $d$ consecutive variables has
trivial successive difference in all $d$ variables in the order
last to first, for all pairs of alternatives. Suppose further
that after any prefix there is a choice of the next variable
forcing the identity regardless of the suffix. Then the function
is identically the identity. Indeed for one variable it is constant
with at least one identity value. Otherwise take any difference
in the last variable. On the first $d-1$ variables the forcing
property remains true, so induction makes this difference trivial.
Now the last variable has no effect and its forcing choice finishes
the proof. Prefix-dependent choices matter here.

If two states have different behaviours, choose a shortest word
$w$ after which their next functions differ. Suppose $|w|\ge 2d$.
Use the first $2d$ positions as $d$ successive pairs and fix the
suffix. After any prefix of fewer than $d$ pairs, choose a letter
and follow it by the common output letter of the current two
states. This output is common by minimality of the length.
Both states return to their respective previous positions because
the next step is the inverse comparison. The remaining word
therefore gives identical final functions, since removing the
pair shortens the word by two. The forcing observation and the
difference lemma contradict the discrepancy at $w$.

Hence all outputs on strings of length at most $2d$ determine
behaviour. On an alphabet of size $e$ an upper bound on the
number of behaviours per side is
$$
 B=e^{\sum_{k=1}^{2d}e^k}.
$$
The behaviour classes form the usual pattern: equal behaviours
give equal outputs and equal next behaviours, and reversal
descends by the same argument on the opposite side.

## Why the rank condition follows too

Call two distinct behaviour classes on one side mergeable if
some common input word sends them to the same class. No such
ordered pair can return to itself by a nonempty even word $u$.
Indeed let $v$ merge the pair, extending it to even length if
needed. Use $d$ consecutive blocks of length $|u||v|$, with
alternatives $u^{|v|}$ and $v^{|u|}$. Append a fixed suffix
distinguishing the original pair by its next functions, and
choose original state representatives to compute the discrepancy.
Every corner with at least one second choice has identity
discrepancy, since the first occurrence merges the pair. The
all-first corner has nonidentity discrepancy. Successive
differences on this cube give that value or its inverse,
contrary to the lemma.

Thus an ordered pair ending distinct and mergeable cannot have
repeated any ordered pair on the same side along the way:
all earlier pairs were distinct and mergeable as well.
There are at most $2B(B-1)$ such ordered pairs including the side.
On the image of any word of length at least $2B(B-1)$ every
continuation is therefore injective. Concatenating two such words
with one intervening step if required shows that their ranks agree
in both directions, exactly the [rank condition](rank-paths.tex).

This proves both ingredients for a mark, with no assumption on
the rank of the original state maps. The usual
[passage to a discrete mark](behavior-tests.tex#L30) now applies.

## Scope

This test needs no splitting observations when the entire relation
of support-preserving maps works. With smaller candidate relations
one must justify their use for the actual tuples of next functions,
on each side. The fixed finite group test need not succeed on
an arbitrary relation merely because its rows are distinct:
for example the full list of support-preserving maps contains all
constant tuples from the support. If two such tuples differ at
just one argument, their quotient under any injective encoding
there already violates the test. Pair connectivity alone is not
proved sufficient here.

## A finite test without specifying groups

The two forbidden patterns in the proof also give a test directly
on a relation of possible next functions. This version can retain
nonlinear constraints. Choose a positive integer $d$, allowed here
to differ from $m-1$. For each ending side use $H$ as above.
A map from $P^s$ to $H$ means a tuple of maps on the coordinate
alphabets of the power, sending supported tuples into $H$.
For a pair of such maps $A,A'$ write
$Z(w)$ for equality of $A_j(w)$ and $A'_j(w)$.

Perform two finite checks:

1. For $s=2d$, group the slots in consecutive pairs. Whenever
   after every prefix of fewer than $d$ pairs one can choose
   the next pair so that $Z$ holds for every suffix, require
   $Z$ everywhere.
2. For $1\le t\le |E_j|^2$ put $s=td$ and use $d$ blocks of
   $t$ slots. For two words $u,v$ of length $t$ require that
   $Z$ on every block choice from $u,v$ containing at least one
   choice of $v$ implies $Z$ on the all-$u$ choice.

Use all pairs of maps in both checks. If they pass, the same
bound $e^{\sum_{k=1}^{2d}e^k}$ and the same rank conclusion follow.
For the first check take the two initial completions to state
tuples and use the transitions as functions of the first $2d$
slots, completing the fixed suffix once throughout. These are
precisely maps of the required kind, and the shortest-word
argument supplies the forcing property. For the second check
the repeated-pair argument produces two block words of equal
length, potentially very long. Keep one slot for each distinct
ordered pair of letters occurring in the two words at $j$.
Repeat this same selection in each block. Precompose the maps
by duplicating these retained slots into the original positions
at **all** arguments. This preserves membership in the power of
$P$ since it just repeats whole tuples. The two compressed choices
at $j$ reproduce exactly the old corner values. The compressed
length is at most $|E_j|^2$, contradicting the check. The fixed
distinguishing suffix is again completed separately.

Thus the test for these two particular implications on powers
is exact at the displayed finite sizes. Failure of an implication
need not yield an actual comparison, since arbitrary maps of
powers into $H$ need not arise from one transition system.
The group condition proves both checks with $d=m-1$ directly:
the difference proof only uses that the two tuples of values
of the maps lie in $H$ at every input.

## Deciding the group condition without a size bound

Write $H_i$ for the occurring records at each argument of any nonempty finite relation $H$. At one argument $j$ specify a list of pairs of records that must have different codes. The original test uses all distinct pairs. No connectivity hypothesis is needed for the following decision.

**Theorem.** Group codes with the required distinctions and $D\cap G_j=1$ exist if and only if, for every required pair $u,v$, the following simultaneous prescription has **no** ordinary solution:
$$
 w\in F(H),\qquad p_i(w)=1\ (i\ne j),\qquad p_j(w)=u^{-1}v .
$$
Here $F$ is the free group and $p_i$ is the letter map sending one tuple to its $i$-th entry. Whenever codes exist, finite groups suffice and can be found effectively.

**Proof.** Evaluating an ordinary witness in the codes would give a nontrivial element of $D$ supported only at $j$. Conversely apply the [word decision and density theorem](Word-Comparisons.tex#L68) with one variable, identity further readings and the displayed prescribed words. If there is no ordinary solution there is no profinite solution. By compactness some finite family of finite quotients of the $F(H_i)$ already excludes the prescription. Indeed the closed conditions in the free profinite group on $H$ run through equality in these finite quotients, and the letters give continuous homomorphisms. Combine all these quotients for all required pairs at once, using the image $G_i$ of each free group.

The resulting subgroup $D$ projects onto each $G_i$. Therefore $D\cap G_j$ is normal in $G_j$ by conjugating with lifts. Quotient only the $j$-th group by this intersection. The new generated subgroup meets that factor trivially, since an element supported there was already supported there before the quotient. None of the required pairs collapses, precisely by the excluded prescriptions. One can enumerate the finite quotients after deciding nonexistence, testing finite subgroup membership. $\square$

In particular, for the full list of self-maps preserving unlabelled $P$, the group test is equivalent to the same group test on the **letters of $P$ itself**. Necessity follows by restricting the codes to constant functions, which occur together for every tuple of $P$. Conversely use as code for a function the entire table of codes of its values, with pointwise group operation. Evaluate a product word supported at $j$ at an arbitrary tuple of $P$. The result is supported only at $j$ in the original generated group, so is trivial. Every input participates. This bypasses enumeration of endomorphisms entirely.

## Refining a record using two histories

There is a further test when one group cannot separate all records at once. Fix $j$. Only the pair projections from $j$ to the other arguments need to be connected. More generally cover the other arguments by $d\ge1$ nonempty sets $K$ for which the projection from $j$ to the tuple on $K$ is connected. In the difference lemma assign a block to each set. Use paths with a common *tuple* neighbour. Each difference then eliminates all coordinates in that set and preserves all earlier eliminations. One can always use $m-1$ singletons under the pair hypothesis.

On each ending side start with the universal equivalence $C$ on $H_j$. Form the relation of ordered pairs of tuples
$$
        (h,h')\in H^2,\qquad h_j\, C\, h'_j .
$$
At $j$ identify all diagonal pairs with one symbol $o$, leaving other pairs separate. Use the occurring ordered pairs as letters at all other arguments. For each off-diagonal letter $v=(u,u')$ at $j$ test the prescription above with target $o^{-1}v$. Join $u$ to $u'$ if the prescription **has** a solution. Replace $C$ by the equivalence generated by these joins, retaining all singleton vertices. This refines $C$. Iterate to stability. Different sides may use different $H$.

**Theorem.** If both terminal equivalences are discrete, the same behaviour bound $e^{\sum_{k=1}^{2d} e^k}$ and eventual rank conclusion hold at $j$, independently of the number of refinements. The group test above is included.

**Proof.** At one round choose simultaneous codes distinguishing $o$ from every off-diagonal symbol with no word witness. Normalize the code of $o$ to the identity by multiplying the tuple codes on the left by the inverse code of one fixed tuple over $o$. The generated subgroup can only decrease. Thus identity at $j$ implies that the corresponding pair lies in the new equivalence. Diagonal pairs always give identity. This is all that is required. If the original group test holds, the codes $b_i(h_i)^{-1}b_i(h'_i)$ on ordered pairs already give these distinctions for every off-diagonal pair in the first round, by the original trivial-intersection property.

Consider two initial states at $j$ and two fixed completions to state tuples. Run them on the same sequence of tuples of $P$. Whenever the final next functions at $j$ are $C$-equivalent for **every** local word of a specified length, the tuple of normalized pair codes belongs to the indicated subgroup for every such input. Each coordinate still depends only on its own word. Therefore the difference lemma holds for this new discrepancy, with the common-tuple version just described.

For the memory bound, take a shortest length $n\ge2d$ at which a pair of next functions differs. We prove round by round that on **all** words of length $n$ the pair belongs to the new equivalence. The initial assertion is automatic. At a given round use the first $d$ pairs of positions and fix any suffix. The return choice after every shorter prefix forces actual equality by minimality of $n$. The forcing argument makes the normalized discrepancy identically trivial, proving the induction step for every suffix. Discreteness contradicts the choice of $n$.

For rank, suppose a distinct mergeable pair of behaviours returns to itself under a nonempty even word. Induct simultaneously on both ending sides that after **every finite word** the next functions belong to the current equivalence, repeating a stable round when necessary. Use the equal-length returning and merging alternatives from the rank proof, followed by any fixed suffix. A merging corner gives equal next functions. By the induction hypothesis the entire input power at this length admits the normalized pair codes, including intermediate words used on connecting paths. Thus the all-returning corner gives identity as well. Its next functions are those after the suffix alone, proving the induction step. At stability this would identify the behaviours on every suffix, impossible. The ordered-pair count gives eventual minimum rank as before. $\square$

These are terminating tests on finite relations. They decide the existence of the specified group encodings and the outcome of the refinement. A persistent equivalence need not be realized by states of an actual discrepancy. Neither supplies a converse to the bounded-pattern criterion.

### Running the refinement on letters

One may run the entire refinement on $P$ in place of $H$, starting with the universal equivalence of letters at $j$. Use each round's codes on pairs of output letters evaluated at the **same input**, so the record equivalence required at $j$ is pointwise equivalence of the two next functions. For every tuple of inputs the two output tuples are in $P$, hence the corresponding tuple of codes lies in that round's subgroup. Run the difference proof for each fixed input tuple separately. At $j$ every possible input is covered. This proves the same conclusion for a discrete terminal letter equivalence. The rest of the coordinates need no histories in the argument.

For a strict separation of these two group tests take
$$
 P=\{(0,0,0),(2,0,1),(1,1,1),(3,1,2),(2,2,2),(1,2,0)\},
$$
with $j$ the first argument. Both pair graphs at $j$ are connected. For any proposed group codes normalize by a common tuple as above. In the normalized generated subgroup each projection to $j$ and one other coordinate contains every $(g,1)$ for $g$ in the group generated at $j$. Indeed along a path with common neighbours we obtain every difference between two letter codes, and a base letter has code one. Commuting two such lifts, one trivial at each of the two other arguments, isolates the commutator at $j$. Trivial intersection therefore makes the normalized group at $j$ abelian. Multiply the six tuples in the displayed order with alternating exponents starting positive. The last two coordinates cancel, the first gives the code of $0$ times the inverse code of $3$. So direct separation fails even for infinite groups.

In the first round use the relation $r_j=A_i+B_k$ modulo three at a triple $(j,i,k)$ with
$$
             r=(0,1,2,0),\qquad A=(0,2,1),\qquad B=(0,2,1).
$$
Take differences of these three codes. Only $0,3$ can remain together. On the restricted pair relation, an unequal first-coordinate pair is now detected exactly by a middle-coordinate pair in $\{(0,1),(1,0)\}$. These equal binary indicators as the first and second codes, with third code zero, give the second round. Thus two rounds suffice. This separates the code tests, without claiming that the earlier connected-cut theorem fails on this ternary example.
