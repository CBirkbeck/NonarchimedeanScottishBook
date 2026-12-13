# Problem 20 for split equations

Let $A$ be a complete Hausdorff perfectoid Tate ring at $p$, $S=A^\circ$,
$B$ an integral $A$-algebra satisfying Swan's square-cube condition, and
$T$ the integral closure of $S$ in $B$. Allow either characteristic.

**Theorem.** Assume that $(f,p)$ is principal in $S$ for each $f\in S$.
Suppose that for every $b\in T$ there are finitely many $x_i\in S$ such that
$$
\prod_i (b-x_i)=0.
$$
Then $B$, with the topology given by the powers of any pseudouniformiser of
$A$ on $T$, is uniform and its separated completion is perfectoid.
The split equations may vary in degree with $b$. No global embedding into
a product, finiteness of $B$, or condition on conductors is required.

See [perfectoid_split_principal](../../LocalPerfectoid/TwentyPolynomial.lean).
In [perfectoid_of_split_equations](../../LocalPerfectoid/TwentyPolynomial.lean)
the principal pair assumption is weakened to the
[one-equation approximation property](Problem20Lattice.md) on $S$.
[perfectoid_of_principal_pairs](../../LocalPerfectoid/TwentySplit.lean) gives
the result directly for any Swan-seminormal $A$-subalgebra of $A^n$.

## Algebraic interpolation

Let $C$ be an $A$-subalgebra of $A^n$ such that $y^2,y^3\in C$ implies
$y\in C$. For $x\in C$, every tuple $y$ with
$y_i-y_j\in\sqrt{(x_i-x_j)}$ belongs to $C$.

In fact $wy\in C$ for every $w\in C$. Induct on the size of a set supporting
$w$, choose a label $k$ in this set and subtract the constant $y_k$.
For every sufficiently large $m$, write
$(y_i-y_k)^m=(x_i-x_k)a_i$ and put $q_i=a_i(y_i-y_k)$.
At any prime where $x_i=x_j$, the values of $q_i,q_j$ agree. Both vanish
if $x_i=x_k$, and otherwise one cancels the nonzero common denominator.
Thus $q$ satisfies the same radical condition. Now
$$
(w(y-y_k))^{m+1}=w^{m+1}(x-x_k)q.
$$
The multiplier of $q$ has lost the label $k$. All sufficiently large powers
therefore lie in $C$, and the square-cube condition descends to the first
power. See [interpolate](../../LocalPerfectoid/TwentyInterpolation.lean).

## Bounded simultaneous roots

For a bounded tuple $x$ choose approximate $p$-th roots $z_i$. For every
pair, an approximate root of $x_i-x_j$ inside its radical ideal shows that
$z_i-z_j$ agrees with an element of that ideal up to a small error.
We impose the closed radical congruences exactly, one label at a time.
At each new label the congruences are compatible by the triangle inclusions.
When inserting one more ideal into the Chinese remainder problem, the necessary
difference lies in its sum with the intersection of the preceding ideals.
The bounded splitting lemma controls the size of the correction.

The precision loss for each binary splitting is $(p-1)p$ powers of the
parameter used for the splitting. At most $n^2$ such losses are charged.
Using a sufficiently deep compatible root of the initial parameter leaves
positive precision. The density result of TwentyCollision then restores the
ordinary radical congruences, so algebraic interpolation places the new tuple in
$C$. See [compatible_root](../../LocalPerfectoid/TwentyCRT.lean).
Boundedness on all coordinates is equivalent to integrality over $S$.

## Passing to an arbitrary split equation

For the equation of $b$, let $C$ consist of tuples $y$ for which some
$a\in B$ agrees with $y_i$ at every prime of $B$ where $b=x_i$, for all $i$.
The element $a$ is unique by reducedness and the split equation, hence gives
an evaluation map $C\to B$ taking $x$ to $b$. The square-cube condition
on $B$ gives relative square-cube closure of $C$ by uniqueness after reduction
at each prime. Apply the tuple result to $C$. Finite successive approximation
changes the precision to a fixed pseudouniformiser independent of the degree
of the equation. Evaluation now gives Frobenius surjectivity on $T$ at that
precision. Integral closedness inside $B$ gives the required injectivity, and
the completion argument applies.

**Scope.** There is no general splitting assertion over $A$ for finite algebras.
Removing this hypothesis and proving one-equation approximation for arbitrary
perfectoid bases are separate remaining tasks in mixed characteristic.
