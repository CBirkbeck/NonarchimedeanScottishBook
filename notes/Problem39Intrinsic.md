# Problem 39. An intrinsic unit test

The theorem `ScottishBook.Question39.ring_criterion` in
[Solution.lean](../LocalPerfectoid/Questions/Q39/Solution.lean)
uses the abstract commutative ring $A$ and the upper degree $j$ alone.
It applies to a Tate affinoid over a complete nontrivially valued
nonarchimedean field, with any plus-ring, in either characteristic.
It applies to nonreduced algebras. All cohomology here is ordinary
sheaf cohomology on the adic spectrum.

The criterion is uniform in the range of degrees but quantifies over
lists of unbounded length. It is not a finite decision algorithm.
The [canonical denominator-one test](Problem39Radii.md#one-refinement-in-the-canonical-subring) uses one refinement per list for all classes and degrees. It also depends only on the abstract ring.

## Statement using only the ring

For an element $x$ of a commutative ring $C$ write $U_C(x)$ for the following condition.

* For every finite nonempty list $c_0,\ldots,c_n$ in $C$ there is one
  $b\in C^\times$ such that $1-c_i b x^m$ is a unit for every $i$ and
  every positive integer $m$.

Let $R$ consist of the $x\in A$ such that $U_{A/\mathfrak p}(\bar x)$
holds for every minimal prime $\mathfrak p$ which is not maximal.
This is a subring, as proved below. No condition is imposed at
isolated zero-dimensional components.

A list $f$ of elements of $R$ is admissible if it is finite, nonempty
and generates the unit ideal of **$A$**. Write $I=(f)R$. At exponent
$m$ use alternating arrays of arity $k$ with entries in $I^{km}$ and
differential
$$
 (d_{f,m}c)_{i_0\ldots i_k}
 =\sum_{a=0}^{k}(-1)^a f_{i_a}^m c_{i_0\ldots\widehat{i_a}\ldots i_k}.
$$
Repeated indices give zero, including in characteristic two.

The condition is the existence of **one** $w\in R\cap A^\times$ with
the following property. For every admissible $f$, every $2\le k\le j+1$,
every $m\ge1$ and every cycle $c$ as above, there are an admissible $h$,
$r\ge m$ and an alternating array $y$ of arity $k-1$ with entries in
$((f)R(h)R)^{(k-1)r}$ satisfying
$$
 (d_{fh,r} y)_{(i_1,a_1),\ldots,(i_k,a_k)}
  =w\left(\prod_{\nu=1}^k f_{i_\nu}^{\,r-m} h_{a_\nu}^{\,r}\right)c_{i_1\ldots i_k}.
$$
Here $fh$ is the full product list. The formal test uses the $R$-span
in $A$ of the monomials of each indicated degree. This agrees with the
ideal power, by expansion. The auxiliary data in this version may
depend on $c$. See [Shift.lean](../LocalPerfectoid/Questions/Q39/Shift.lean)
and [Projected.lean](../LocalPerfectoid/Questions/Q39/Projected.lean).

**Theorem.** This condition is equivalent to the existence in each
degree $1,\ldots,j$ of a topologically nilpotent unit annihilating
$H^i(\operatorname{Spa}(A,A^+),\mathcal O^+)$.

## Recognizing bounded elements of a domain

Let $C$ be an affinoid domain which is not a field. Then $U_C(x)$
is equivalent to $|x|_{\sup}\le1$. One direction follows by taking
$b$ to be a sufficiently small nonzero constant. All $c_i b x^m$
then have supremum seminorm strictly less than one.

For the converse choose a finite injective Noether normalization
$T=K\langle X_1,\ldots,X_d\rangle\to C$. We have $d>0$ since a
domain finite over a field is a field. Write $X=X_1$, and let $n$
be a bound on the degrees of minimal polynomials of elements of $C$
over $T$, for example the number of module generators. Apply $U_C(x)$
once, with the list $X,X^2,\ldots,X^{n+1}$. Fix the resulting unit
$b$. For any $m\ge1$ let $y=b x^m$ with minimal polynomial $p$. Its
reverse $p^*(Z)=Z^{\deg p}p(1/Z)$ satisfies
$$
             p^*(X^i)\in T^\times,\qquad 1\le i\le n+1.
$$
Indeed, put $z=X^i y$. The element $(1-z)^{-1}$ is integral over $T$.
Its reversed minimal polynomial evaluated at $1-Z$ therefore vanishes
at $z$ and takes the value one at $Z=1$. The minimal polynomial of
$z$ divides this polynomial over the integrally closed domain $T$.
Its value at one is a unit, and scaling the roots of $p$ identifies
this value with $p^*(X^i)$.

Each of these units has constant term one, hence Gauss norm one.
The interpolation points have pairwise differences of Gauss norm
one. A polynomial of degree at most $n$ bounded by one at these
points has coefficients of norm at most one. Subtract its value at
the first point, divide by the corresponding linear factor, and
apply induction on the other points. The coefficient bound for $p^*$
gives the same bound for $p$. The supremum seminorm formula for
a minimal polynomial over a finite normalization yields $|b x^m|_{\sup}\le1$.
Thus $|x|_{\sup}^m\le|b^{-1}|_{\sup}$ for every $m\ge1$.
This proves the claim. The proof is in
[Interpolation.lean](../LocalPerfectoid/Questions/Q39/Interpolation.lean),
[Coordinate.lean](../LocalPerfectoid/Questions/Q39/Coordinate.lean)
and [UnitBound.lean](../LocalPerfectoid/Questions/Q39/UnitBound.lean).


## Zero-dimensional components and nilpotents

Write $O=A^\circ$. There are finitely many minimal primes. The ones
which are maximal give isolated points in the spectrum, since each is
disjoint from every other irreducible component. Choose the idempotent
$e$ which is one on these components and zero on the others. This works
also for the nonreduced ring, by lifting through the nilradical. The
supremum seminorm is the supremum of the seminorms on the minimal prime
quotients. Consequently the test on these quotients recovers exactly
$$
                 R=\{x\in A:(1-e)x\in O\}.
$$
In particular $R$ is an open subring containing $O$. The calculation is
in [Supports.lean](../LocalPerfectoid/Questions/Q39/Supports.lean) and
[Projected.lean](../LocalPerfectoid/Questions/Q39/Projected.lean).

Here is why the extra elements allowed in $R$ do not affect the test.
Take a pseudouniformizer $\pi\in O$. For either ring, admissibility is
equivalent to the ideal containing a power of $\pi$, by clearing a
finite expression for one. Each positive chart class is killed by some
power of $\pi$. Over $R$ this implies annihilation by $e$, since
$e/\pi^n\in R$ for every $n$.

Over $O$ we prove more. Every $v\in O$ supported on finitely many
classical points kills positive cohomology already at each finite
numerator level. If $v$ vanishes at every classical point then
$v/\pi^n\in O$ for all $n$, which gives the result by the level
annihilator. Otherwise pick a point $x$ in its support. Choose $a$
maximizing $|f_a(x)|$, necessarily nonzero. Use the Chinese remainder
theorem to find $c\in A$ supported on $x$ with
$c(x) f_a(x)^m=v(x)$. Indeed multiply $v$ by a lift of the inverse
of $f_a(x)^m$ at $x$ which vanishes on the rest of the finite support.
Then $c I^m\subseteq O$, by the bound on each monomial at $x$ and
vanishing at every other point. Inserting $a$ in the first slot and
multiplying by $c$ gives a primitive for $c f_a^m$ times each cycle.
Subtract $c f_a^m$ from $v$ and induct on the support. This proves
the claim, in particular for $v=e$, without dividing in $O$ or
cancelling a zero divisor. See
[Isolated.lean](../LocalPerfectoid/Questions/Q39/Isolated.lean).

## Passage to integral cohomology

One may replace the unit $w$ in the test by some $\pi^N$, since
$\pi^N/w$ eventually belongs to the open subring. The converse uses
$w=\pi^N$. Transfer the resulting individual-class test between $O$
and $R$ by [Change.lean](../LocalPerfectoid/Questions/Q39/Change.lean).
The two multipliers needed to move coefficients into integral extensions
of the other model are $1$ and $1-e$, since $O\subseteq R$ and
$(1-e)R\subseteq O$. The transferred annihilator is $(1-e)\pi^N$,
which acts exactly as $\pi^N$ in positive degrees by the preceding
calculation. This gives the equivalence for the two models.

[PlusCriterion.lean](../LocalPerfectoid/Questions/Q39/PlusCriterion.lean)
identifies the test over $O$ with boundedness for every plus-ring.
The comparison uses special-fibre sheaf cohomology modulo $\pi^{N+1}$,
elementwise torsion in positive degree and a lifting argument. See
[the geometric proof](review/Problem39Modules.md) for the details.
It avoids taking integral cohomology through an inverse limit.
[Intrinsic.lean](../LocalPerfectoid/Questions/Q39/Intrinsic.lean) combines
these arguments. [ModelIso.lean](../LocalPerfectoid/Questions/Q39/ModelIso.lean)
and [UnitTestIso.lean](../LocalPerfectoid/Questions/Q39/UnitTestIso.lean)
transport both parts of the test along arbitrary ring isomorphisms.
The independent [challenge](../LocalPerfectoid/Questions/Q39/Challenge.lean)
specifies the scalar action on every open and quantifies over all
compatible pairs of definition. The theorem `ScottishBook.Question39.intrinsic`
proves the resulting invariance statement. The original challenge concerns strict affinoids. The theorems below extend the criterion to arbitrary positive polyradii.

## Further equation tests

[The canonical simultaneous criterion](../LocalPerfectoid/Questions/Q39/CanonicalEquations.lean) uses only the abstract ring $B$ and the upper degree $j$. In the unique subring defined by the unit test on the nonfield minimal components, choose one scalar invertible in $B$. For each finite source list generating the unit ideal of $B$, one auxiliary list works for **all** cycles in degrees $1$ through $j$, with both exponents one. This includes nonreduced affinoids of arbitrary positive polyradii. The [proof](Problem39Radii.md#one-refinement-in-the-canonical-subring) establishes invariance of bounded annihilation under closed nil thickenings and treats isolated field components by insertion.

[The arbitrary-radius theorem](../LocalPerfectoid/Questions/Q39/RadiusIntrinsic.lean) proves the same abstract-ring criterion for continuous Banach quotients at any positive real polyradii. It includes nonreduced algebras and isolated field components. The [proof](Problem39Radii.md#the-intrinsic-unit-test-at-arbitrary-positive-real-radii) uses a finite family of multiplicative norms on each domain component and lifts approximate idempotents. The intrinsic finite-family version also has both denominators one.

For [arbitrary positive polyradii](Problem39Radii.md), [radius_equations](../LocalPerfectoid/Questions/Q39/RadiusEquations.lean) proves the simultaneous denominator-one criterion in any open bounded subring. The field need only be complete, nontrivially valued and nonarchimedean. The result includes singular and nonreduced algebras. One auxiliary list works for all cycles and all requested degrees for a given source list.

For every complete Hausdorff sheafy Tate pair, the [finite-family theorem](../LocalPerfectoid/Questions/Q39/AdicFinite.lean) gives a denominator-one test in any open subring of power-bounded elements. Here the auxiliary list can depend on a specified finite family of cycles. No coherence assumption is needed.
