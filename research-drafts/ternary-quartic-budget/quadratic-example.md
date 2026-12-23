# Quadratic-field example (research draft companion)

## A mixed example checked in Lean

Take $q=x^2-2y^2$, $F=q^2+qz^2+z^4$ on $y\le x\le2y$, $|z|\le y$ in the integer lattice. The identity $4F=(2q+z^2)^2+3z^4$ gives positivity off the single ray and the transverse completed-square residual $3z^4/4$. On the axis the linearization of $q$ is nonzero across the ray in the $xy$ plane. This is a two-order example with a bounded third coordinate.

At budget 1 the nonzero points are exactly
$$
 x+y\sqrt2=(1+\sqrt2)^m,\quad m\ge1,\qquad
 z=0\ \text{or}\ (m\text{ odd and }z=\pm1).
$$

Indeed $4F=(q+2z^2)^2+3q^2$ as well. The two identities restrict $q$ and $z$ to $0,\pm1$. For positive $x,y$ with $|q|\le1$ the inverse step $(2y-x,x-y)$ preserves $|q|$ and decreases $y$ until $(1,1)$, so $q\ne0$. The forward step changes its sign. This includes the wall at $m=1$. There are four progressions for the square of the step, with unrestricted coefficient $4/\log(3+2\sqrt2)$. Its inverse preserves the cone on the tail, with the expected finite initial exceptions.

[QuadraticTail.lean](QuadraticTail.lean) checks the integer classification in both directions, injectivity of the pair sequence and preservation of the full polynomial by the squared step and its inverse. The Lean sequence starts at index zero for $m=1$. The earlier project record reports that Lean 4.36.0 with Mathlib and the local module directory on LEAN_PATH passed both commands on 22 December; these were not freshly rerun in this edition. The printed declarations use only propext, Classical.choice and Quot.sound or a subset. The field argument and counting estimates above are mathematical proofs in prose.

~~~sh
lean -DautoImplicit=false -o QuadraticTail.olean QuadraticTail.lean
leanchecker -v QuadraticTail
~~~

