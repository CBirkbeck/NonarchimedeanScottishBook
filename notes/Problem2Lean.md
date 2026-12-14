# Question 2 in Lean: the signed construction

The [proposed example](Problem2Sheafy.md) uses a change of coordinates on
a perfectoid circle. This note gives a direct argument for **odd primes**
which avoids tilting the global ring. [sheafy_over](../LocalPerfectoid/Questions/Q02/Sheafy.lean)
proves the full [geometric statement](../LocalPerfectoid/Questions/Q02/Geometric.lean)
over every complete algebraically closed nonarchimedean field of mixed
characteristic with odd residue prime. The specialisation `sheafy_C3`
has no hypotheses.

## A direct obstruction to Frobenius

Write $f:B\to D$, $g:C\to D$ for the restrictions and $\rho=|p|<1$.
Keep the notation of §§1–2 of the proposed example. For this argument
one change per monomial suffices. Use the signed tilt change
$W\mapsto w(1-a)$ with $a_1=(a^{1/p})^\sharp=pz/w$.
Here $p$ in the expression for $a_1$ is an element of the untilt.
Choose a tower $a_n$ of compatible roots in $D$ extending $a_1$.
Thus $s=p$ in the notation of §4, which is in the required interval
for $p\ge3$. Take $\delta=\rho^{1/p}<1$.

In Lean the symbols `Change.w` and `Change.W` stand for the **first roots**
$w_1,W_1$. The restriction of $W_1$ is specified by the limit
$$g(W_1)=f(w_1)\lim_{n\to\infty}(1-a_{1+n})^{p^n}.$$
For $q_j=\lim_n(1-a_{j+n})^{p^n}$ the corrected difference theorem gives
$q_{j+1}^p=q_j$. At $j=1$ the first finite approximation has error at
most $\rho^2$. The mixed terms of $(1-a_2)^p$ have norm at most
$\rho\delta$, so $\|q_1-(1-a_1)\|\le\rho\delta$.
In particular $\|q_1-1\|\le\rho$. Linearising $(1+x)^p$ at $x=q_1-1$
gives
$$
 \|q_0-(1-pa_1)\|\le\max(\rho^p,\rho^3,\rho^2\delta)
 \le\rho^2\delta .
$$
Consequently
$$
 \|f(w)-g(W)-p^2z\|\le\rho^2\delta,\qquad
 \|g(W_1)-f(w_1)\|\le\rho.
$$
The first inequality on a Gauss family yields a lift of every $d\in D$
of norm at most $\rho^{-2}\|d\|$ by geometric correction. The lift need
not be linear. This bound suffices for the construction and makes no
claim of optimality.

Choose $z=u^{-1}v^3$ and $t=(p^2)^{1/p}u^{2/p}y^{3/p}$ on the annulus.
Then $\|t\|=1$ and $g(t^p)=p^2z$. In the product $B\times C$ consider
$$x=(w,W+t^p).$$
Its discrepancy has norm at most $\rho^2\delta$. Subtracting a lift of
norm at most $\delta$ produces an integral global element $a$ with
$\|a-x\|<1$.

Let $P$ extract the coefficient of $u^{-1/p}v^{3/p}$ at torus exponent
zero. It vanishes on $f(B)$. On untwisted annulus monomials this coefficient
can only come from $u^{2/p}y^{3/p}$, giving the bound $\rho^{2/p}$ on the
unit ball. On a monomial involving a latest torus variable it is at most
$\rho$. For a positive numerator $m$ of its exponent the only possible
constant term has $m=pj$, and $p$ divides $\binom{pj}{j}$. For a negative
numerator write $X=x_0+y_0$ modulo $p$, where the two terms have degrees
$1$ and $1-p$ in that variable. With $V=X^{-1}$ and $u_0=x_0^{-1}$, use
$V=u_0-u_0 y_0 V$ modulo $p$. Iteration forces a coefficient larger than
$\rho$ to persist after multiplying by arbitrarily high powers of $y_0$,
contrary to $\|y_0\|<1$. These calculations extend to the completion by
the Gauss approximation property.

Suppose $a$ had an integral global root $b$ modulo $p$. Then
$\|b_C^p-(W_1+t)^p\|<1$. Power multiplicativity and the binomial estimate
give $\|b_C-(W_1+t)\|<1$. Applying $P g$ gives a contradiction since
$$
 P g(b_C)=0,\qquad \|P g(W_1)\|\le\rho
 <\rho^{2/p}=\|P g(t)\|,\qquad
 \|P g\|\le\rho^{2/p}.
$$
This produces a failure of integral Frobenius on the actual subring
$B\times_D C$.

## What is checked

The first criterion [signed_criterion](../LocalPerfectoid/Questions/Q02/SignedCriterion.lean)
assumes no perfectoidness or splitting. It uses the monomial data to prove
that all three input rings are perfectoid, that their difference square is
strict, and that the global ring is a complete uniform nonperfectoid Tate
ring with uniform completed localisations at each single Laurent cut.

The stronger [toric_criterion](../LocalPerfectoid/Questions/Q02/ToricCriterion.lean)
replaces the norm hypotheses by an isometric disc restriction and a
description of the two endpoint norms on the annulus. It also requires
that each overlap monomial can be cleared by a nonnegative integer power
of $u$. It proves that the equaliser is a characteristic-zero domain with $p$
a pseudouniformiser. It proves stable uniformity and sheafiness and gives
a cover of its full adic spectrum by two perfectoid rational localisations.

All paths below are relative to [the Q02 directory](../LocalPerfectoid/Questions/Q02).
The namespaces are `ScottishBook.Question02.Carry` and `ScottishBook.Question02.Graph`.

| Declaration | Content |
| --- | --- |
| [GaussFamily.perfectoid](../LocalPerfectoid/Questions/Q02/GaussPerfectoid.lean) | Perfectoidness from monomial roots on a normalised Gauss family, also for a power-multiplicative annulus norm. |
| [tower](../LocalPerfectoid/Questions/Q02/CarryEstimate.lean), [Change.bounds](../LocalPerfectoid/Questions/Q02/SignedChange.lean) | Compatible corrected roots, both quantitative estimates and their transfer to the coordinate change. |
| [lift_of_monomials](../LocalPerfectoid/Questions/Q02/BoundedLift.lean), [split](../LocalPerfectoid/Questions/Q02/SignedChange.lean) | A bounded preimage for every element of the completed overlap. |
| [positive_projection and negative_projection](../LocalPerfectoid/Questions/Q02/Projection.lean) | Cancellation for both signs, including the estimate modulo $p$. |
| [no_root](../LocalPerfectoid/Questions/Q02/RootObstruction.lean), [not_perfectoid_of_no_root](../LocalPerfectoid/Questions/Q02/FibreProduct.lean) | Gluing the witness, excluding roots and applying Tau Ceti’s integral Frobenius theorem. |
| [gauss_obstruction](../LocalPerfectoid/Questions/Q02/GaussObstruction.lean) | The complete uniform Tate equaliser fails `IsPerfectoidTateRing p`, given the displayed chart, Gauss family, coordinate change and monomial tests. |
| [tilted_not_surjective](../LocalPerfectoid/Questions/Q02/TiltedDifference.lean) | In characteristic $p$, tests with unit coefficient and annulus weights tending to zero contradict open mapping. Density follows separately when the second chart has dense image. |
| [closed_relation](../LocalPerfectoid/Questions/Q02/GraphBound.lean) | Closedness and injectivity for each Laurent equation in the restricted-series presentation, assuming square multiplicativity. |
| [Exact.modOut](../LocalPerfectoid/Questions/Q02/GraphExact.lean), [Strict.exact_graph](../LocalPerfectoid/Questions/Q02/SeriesExact.lean) | Exactness of the graph quotients from a strict difference square. Cancellation is needed only on the overlap. |
| [Strict.uniform_graph](../LocalPerfectoid/Questions/Q02/UniformSquare.lean), [Strict.uniform_laurent](../LocalPerfectoid/Questions/Q02/LaurentStep.lean) | The closed range theorem gives the induced topology. Uniformity transfers to the actual completed Laurent localisations. |
| [signed_laurent](../LocalPerfectoid/Questions/Q02/ChartPair.lean) | Both halves of every single Laurent cut on the signed equaliser are uniform, given the change data and perfectoid input charts. |

## Recovering the two opens

[Square.Strict.perfectoid_cover](../LocalPerfectoid/Questions/Q02/LaurentRecovery.lean)
uses the strict square from the criterion. For the cut $u$, we prove
bijectivity of
$$
 C\langle X\rangle/(u-X)\to D\langle X\rangle/(u-X),\qquad
 B\langle X\rangle/(1-uX)\to D\langle X\rangle/(1-uX).
$$
Here each occurrence of $u$ denotes its own restriction. These are the
two tests in the theorem. They involve no quotient of the global ring.
Once they hold, exactness identifies the global quotient on either side
with the corresponding local quotient on the chart that remains.
Open mapping gives the inverse continuity. The result is a cover of
$\operatorname{Spa}(A,A^\circ)$ by two rational subsets with perfectoid
completed localisations for every pair of definition of $A$.

The proof of the two tests is now internal to Lean.

* [Endpoints](../LocalPerfectoid/Questions/Q02/Endpoints.lean) treats the disc by clearing
  negative powers of $u$ on the overlap monomials. The elements $a$ with
  $au^n\in f(B)$ for some $n$ form a dense subring. By isometry an equation
  $f(b)=au^n$ gives $\|b\|=\|a\|$. On the annulus the dense subring is
  $g(C)$. For $g(c)\ne0$, choose $n$ so large that the outer norm of
  $c/u^n$ is at most $\|g(c)\|$. Its inner norm is unchanged, so again
  the lift has no loss.
* [CoefficientShift](../LocalPerfectoid/Questions/Q02/CoefficientShift.lean)
  lifts finite sums by sending a term $aX^j$ to $bX^{n+j}$ whenever
  $a=\varphi(b)r^n$ and $X=r$ on the overlap. The lift preserves the
  bound even when several terms have the same new exponent.
  [GraphPolynomial](../LocalPerfectoid/Questions/Q02/GraphPolynomial.lean)
  proves cancellation for finite polynomials by clearing denominators
  and using the coefficient recurrence for a graph multiple.
* [FiniteSeries](../LocalPerfectoid/Questions/Q02/FiniteSeries.lean),
  [DenseGraph](../LocalPerfectoid/Questions/Q02/DenseGraph.lean) and
  [GraphComparison](../LocalPerfectoid/Questions/Q02/GraphComparison.lean)
  pass the two statements to completed series using density,
  bounded lifting and closedness of the principal ideals.

## Inverting the coordinate change in mixed characteristic

The [triangular criterion](../LocalPerfectoid/Questions/Q02/TriangularCriterion.lean)
uses the following direct replacement for the inverse on the tilt. Write
$w_n$ for the original unit tower and $b_n$ for the small coefficient
tower, with $b_1=pz$ for the prescribed earlier monomial $z$.
[exists_twist](../LocalPerfectoid/Questions/Q02/Twist.lean) constructs
a compatible unit tower $W_n$ over the completed overlap, with
$
 \|W_n w_n^{-1}-(1-b_n w_n^{-p})\|\le |p|.
$
All the units and their inverses have norm one. The signed criterion
uses the level-one comparison given by `Twist.change`.

Suppose a closed subring contains the $b_n$, $W_n$ and $W_n^{-1}$.
At each level, $w_n^{-1}$ is a fixed point modulo $p$ of
$
 y\longmapsto W_n^{-1}(1-b_n y^p).
$
On the unit ball this map has Lipschitz constant at most $\|b_n\|<1$.
Finite iteration starting at zero produces a subring element within
$|p|$ of $w_n^{-1}$. For any fixed $j$, take such an approximation at
level $j+k$ and raise it to $p^k$. The error is at most $|p|^{k+1}$.
Thus $w_j^{-1}$ belongs to the closed subring. The same reasoning with
$W_n+b_n(w_n^{-1})^{p-1}$ recovers $w_j$. This does not require
a uniform contraction factor across the levels. See
[DeepRoots](../LocalPerfectoid/Questions/Q02/DeepRoots.lean) and
[TwistInverse](../LocalPerfectoid/Questions/Q02/TwistInverse.lean).

[Triangular.dense](../LocalPerfectoid/Questions/Q02/Triangular.lean)
applies this result by induction on the stage of each variable, in the
closure of the annulus image. Its algebraic inputs say that $b_n$ uses
only previously recovered variables and elements of the image, and that
all original monomials are generated by those towers and the image.
[TwistDegrees](../LocalPerfectoid/Questions/Q02/TwistDegrees.lean)
uses the same congruence to prove the two degree tests above. One gives
$w_n,w_n^{-1},b_n$ and the earlier factor degrees $1,-1,0,0$ respectively
and checks that the chosen coefficient vanishes in nonzero degree.

The conclusion
[SheafyCounterexampleOver](../LocalPerfectoid/Questions/Q02/Geometric.lean)
includes an isometric field map, a nonempty spectrum, failure of
perfectoidness at every prime and an adic space for every pair of
definition. Each nonempty member of the two-open cover has a nonzero
perfectoid affinoid model with its completed integral subring. The
identifications of restrictions use the repository's
[HasMixedModel](../LocalPerfectoid/Shared/MixedSpace.lean) in the
category of pre-adic spaces.

## Stable uniformity and sheafiness

The following statement is independent of the toric construction and
works at **every prime**. Suppose $A$ is a complete Hausdorff Tate ring
with a commutative square of continuous ring homomorphisms whose
underlying difference sequence
$
 0\longrightarrow A\longrightarrow B\oplus C\longrightarrow D
 \longrightarrow 0
$
is exact. If $B,C,D$ are perfectoid at $p$, then $A$ is stably uniform
and sheafy. The maps need not be given as rational restrictions.
[Presented](../LocalPerfectoid/Questions/Q02/Presentation.lean) packages
just these hypotheses. No strictness or uniformity of $A$ is assumed.

1. The injection into the product has closed image. Open mapping gives
   the induced topology and hence uniformity. Applying open mapping to
   the difference gives lifts of coefficient families tending to zero.
   [OpenLifts](../LocalPerfectoid/Questions/Q02/OpenLifts.lean) chooses a
   preimage whose norm is within the target norm of the infimum in each
   fibre. This works without a linear splitting.
2. [SpectralModel](../LocalPerfectoid/Questions/Q02/SpectralModel.lean)
   puts a power-multiplicative norm on each term without changing its
   uniformity. The argument also works when a localisation vanishes.
3. [Presented.laurent](../LocalPerfectoid/Questions/Q02/Iterate.lean)
   applies the graph calculation. Each of the three local quotients is
   a perfectoid rational localisation, so the new square satisfies
   exactly the hypotheses needed at the next step.
4. [Presented.stable](../LocalPerfectoid/Questions/Q02/StableSquare.lean)
   adapts the finite tower argument from [ManyFractions](../LocalPerfectoid/Shared/ManyFractions.lean).
   In the target $Y=A\langle f_1/g,\dots,f_m/g\rangle$ the element $g$
   is a unit. For a pseudouniformiser $\pi$ of $A$, some $\pi^n/g$
   is power-bounded in $Y$. Adjoin it first, then adjoin each $f_i/g$.
   After scaling by a unit each step is a Laurent equation. The universal
   property exhibits $Y$ as a continuous retract of the last ring in the
   tower. Its power-bounded elements are therefore bounded.
5. The same file proves `Presented.sheafy` and `Presented.sheafy_plus`
   by the Buzzard–Verberkmoes theorem in Tau Ceti, including the
   sheaf condition for complete separated topological rings on all opens.

## The concrete disc and overlap

The reduction to a single chart is
[reduce_to_annulus](../LocalPerfectoid/Questions/Q02/AnnulusCriterion.lean).
It chooses a complete Gauss field by the repository's fraction-field
construction. It then constructs the disc, circle, coefficient projection
and changed coordinate towers before applying the annulus
construction. The field $K$ here is complete, algebraically closed,
ultrametric and of characteristic zero, with $|p|<1$ and $p\ge3$.

* [Exponents](../LocalPerfectoid/Questions/Q02/Exponents.lean) uses
  $\mathbf Q^2\times\mathbf Q^{(\mathbf N)}$ as the ambient group and
  imposes the $\mathbf Z[1/p]$ and sign conditions by submonoids. To
  assign a fresh index to $x$, pair a strict upper bound for its support
  with an injective natural number code for $x$. Every variable in $x$
  and all its successive roots has index strictly less than this one.
  Unassigned indices can remain unchanged.
* [GaussCharts](../LocalPerfectoid/Questions/Q02/GaussCharts.lean) takes
  the closures of the two monoid algebras in a common complete Gauss
  field. [Coordinates](../LocalPerfectoid/Questions/Q02/Coordinates.lean)
  extends each coefficient functional continuously from finite sums.
* [Disc](../LocalPerfectoid/Questions/Q02/Disc.lean) proves perfectoidness
  of both rings, isometry of the inclusion, denominator clearing and the
  claimed coefficient identities. In particular the test functional
  annihilates the image of the completed disc.
* [MonomialTowers](../LocalPerfectoid/Questions/Q02/MonomialTowers.lean)
  constructs the towers for all monomials, with a common choice of roots
  of $p$ and $\delta=|p^{1/p}|$.

## The completed annulus and the last variable

[ChangedFamily](../LocalPerfectoid/Questions/Q02/ChangedFamily.lean) multiplies each
original overlap monomial by its finite product of correction factors.
Each factor has residue one. In any nonzero finite sum the perturbation
has norm strictly smaller than the largest coefficient, proving
[orthogonality](../LocalPerfectoid/Questions/Q02/Orthogonal.lean) without any uniform
bound away from one on the infinitely many factors.

Write $m_x$ for a changed monomial with first two exponents $(a,b)$
and put $h=a+b$. [AnnulusRing](../LocalPerfectoid/Questions/Q02/AnnulusRing.lean)
uses the closed span of $(m_x,p^{-h}m_x)$ in $D\times D$.
The two projections give the endpoint norms. The first is injective by
[coefficient uniqueness](../LocalPerfectoid/Questions/Q02/BoundaryCompletion.lean).
The normalised generators are scaled by $p^{\max(h,0)}$ and have
compatible roots. [Generation](../LocalPerfectoid/Questions/Q02/Generation.lean)
recovers every original monomial by induction on its finite support.

[Grading](../LocalPerfectoid/Questions/Q02/Grading.lean) takes the closed spans at a fixed
torus degree. [Earlier](../LocalPerfectoid/Questions/Q02/Earlier.lean) puts all earlier
corrections in degree zero, including their inverses by geometric
approximation. [LastIndex](../LocalPerfectoid/Questions/Q02/LastIndex.lean) removes the
largest assigned index from the support, factoring off its signed
power. Higher unassigned indices pose no problem. [Sheafy](../LocalPerfectoid/Questions/Q02/Sheafy.lean)
then supplies every field, ring, map and coefficient hypothesis.

This signed proof leaves residue prime two and the sharp splitting
constant of the separate tilted construction outside its scope. The
original characteristic-$p$ challenge and nonsheafy examples are unchanged.
