# Question 2 in Lean

**The answer is negative even for a stably uniform sheafy Tate domain in
mixed characteristic, at every prime.** The Lean theorem
[negative_answer](../LocalPerfectoid/Questions/Q02/PerfectoidSpace.lean)
uses the [definition of a perfectoid space from Question 26](../LocalPerfectoid/Questions/Q26/Challenge.lean).
It gives a nonempty perfectoid adic spectrum over $\mathbf C_p$ with a
complete affinoid presentation whose ring fails perfectoidness at every
prime. [perfectoid_space_over](../LocalPerfectoid/Questions/Q02/PerfectoidSpace.lean)
works over every complete algebraically closed nonarchimedean field $K$
of characteristic zero with $|p|<1$.

The more detailed [sheafy_over](../LocalPerfectoid/Questions/Q02/Sheafy.lean)
gives the two rational opens and the isomorphisms on the nonempty
restrictions for every pair of definition. The proof uses a direct
calculation on the original rings. Its key step is to test **two successive
roots**. This allows the same proof to work at $p=2$.

## The quantitative choice

Write $f:B\to D$, $g:C\to D$ for the disc and annulus restrictions to
the circle. Choose compatible roots of $p$ in $K$ and put

$$
 \rho=|p|,\quad s=p^{1/p},\quad
 \alpha=|s|,\quad \delta=|p^{1/p^2}|,\quad c=p^2s .
$$

The annulus has inner radius one and outer radius $|d|^{-1}$ with
$d^2=c$. For each overlap monomial $z$ choose a fresh invertible torus
coordinate $w$, with $w_0=w$ and $w_{n+1}^p=w_n$. In formulas on $D$
we suppress restriction maps on monomials. Take compatible roots $b_n$
with $b_1=ps z$ and set $a_n=b_n w_n^{-p}$. Thus
$a_1=ps z/w$, $\|a_1\|=\rho\alpha$ and $\|a_2\|=\alpha\delta$.
Define the changed tower by

$$
 q_j=\lim_{n\to\infty}(1-a_{j+n})^{p^n},\qquad
 g(W_j)=f(w_j) q_j .
$$

The corrected difference theorem gives $q_{j+1}^p=q_j$ and
$\|q_j-(1-a_j)\|\le\rho$. [DeepEstimate](../LocalPerfectoid/Questions/Q02/DeepEstimate.lean)
improves the bound at the first two levels. For $q_1$, the error after
the first step is at most $\rho^2$. The mixed terms of $(1-a_2)^p$
have norm at most $\rho\alpha\delta$. The error from replacing
$(-a_2)^p$ by $-a_1$ vanishes for odd primes and has norm at most
$\rho\|a_1\|$ for $p=2$. Since $\rho\le\alpha\delta$, we get

$$
 \|q_1-(1-a_1)\|\le\rho\alpha\delta,\qquad
 \|q_1-1\|\le\rho\alpha.
$$

For $x=q_1-1$, the error in replacing $(1+x)^p$ by $1+px$ is at most
$\max(\|x\|^p,\rho\|x\|^2)$. Even at $p=2$, this is bounded by
$\rho^2\alpha^2\le\rho^2\alpha\delta$. The resulting estimates
in [DeepChange](../LocalPerfectoid/Questions/Q02/DeepChange.lean) are

$$
 \|f(w)-g(W_0)-cz\|\le |c|\delta,\qquad
 \|g(W_2)-f(w_2)\|\le\alpha\delta.
$$

Geometric correction on the Gauss family lifts any $x\in D$ through
$f-g$ with norm at most $|c|^{-1}\|x\|$. This proves strictness. No
linearity of the choice of lifts or optimality of this bound is needed.

## The obstruction to integral Frobenius

Choose $z=u^{-1}v^3$. The normalised annulus monomial $t$ with
overlap exponent $(-1/p^2,3/p^2)$ has norm one and satisfies
$g(t^{p^2})=cz$. The element

$$
 (w,W_0+t^{p^2})\in B\times C
$$

has discrepancy at most $|c|\delta$. Subtracting a lift of norm at
most $\delta$ produces an integral global element $a$ at distance
strictly less than one from this pair.

Let $P$ read the coefficient of $u^{-1/p^2}v^{3/p^2}$ at torus
exponent zero. Set $r=\|Pg(t)\|=\|g(t)\|$. The strict inequality
$\alpha\delta<r$ follows from

$$
 (\alpha\delta)^{p^2}=(\rho\alpha)^p
 \le \rho^2\alpha^2 < \rho^2\alpha = r^{p^2}.
$$

The functional vanishes on $f(B)$. On an unchanged normalised
monomial of $C$ only the test monomial can contribute. For a monomial
involving a latest changed variable, the bound is $\rho$. For a
positive numerator $m$ the only possible constant term has $m=pj$,
and $p$ divides $\binom{pj}{j}$. For a negative numerator write
$X=x_0+y_0$ modulo $p$, of degrees $1$ and $1-p$, respectively.
With $V=X^{-1}$ and $u_0=x_0^{-1}$, iterate $V=u_0-u_0y_0V$ modulo
$p$. A coefficient larger than $\rho$ would persist after multiplying
by arbitrarily high powers of $y_0$, contradicting $\|y_0\|<1$.
Passing to the Gauss completion gives $\|Pg\|\le r$.

If the equaliser were perfectoid, integral Frobenius modulo $p$ would
provide integral $b,y$ in the equaliser with $b^p\equiv a$ and
$y^p\equiv b$ modulo $p$. In the annulus the binomial estimate
and power multiplicativity imply successively

$$
 \|b_C-(W_2^p+t^p)\|<1,\qquad
 \|y_C-(W_2+t)\|<1 .
$$

But $Pg(y_C)=Pf(y_B)=0$, while
$\|Pg(W_2)\|\le\alpha\delta<r=\|Pg(t)\|$.
This contradicts the bound on $Pg$. The contradiction is checked in
[SecondRoot](../LocalPerfectoid/Questions/Q02/SecondRoot.lean) and
[DeepObstruction](../LocalPerfectoid/Questions/Q02/DeepObstruction.lean).

## Proof organisation

[deep_criterion](../LocalPerfectoid/Questions/Q02/DeepCriterion.lean)
combines this calculation with the geometric argument below.
[AnnulusCriterion](../LocalPerfectoid/Questions/Q02/AnnulusCriterion.lean)
specialises it to the concrete disc, circle and unit towers.
[Sheafy](../LocalPerfectoid/Questions/Q02/Sheafy.lean) supplies the annulus data.
The earlier single-root criteria for odd primes remain available
as independent sufficient conditions.

All paths below are relative to [the Q02 directory](../LocalPerfectoid/Questions/Q02).
The main namespaces are `ScottishBook.Question02.Carry`, `ScottishBook.Question02.Graph` and `ScottishBook.Question02.Toric`.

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

The [two-root criterion](../LocalPerfectoid/Questions/Q02/DeepCriterion.lean)
uses the following direct replacement for the inverse on the tilt. Write
$w_n$ for the original unit tower and $b_n$ for the small coefficient
tower, with $b_1=ps z$ for the prescribed earlier monomial $z$.
[exists_twist](../LocalPerfectoid/Questions/Q02/Twist.lean) constructs
a compatible unit tower $W_n$ over the completed overlap, with
$$
 \|W_n w_n^{-1}-(1-b_n w_n^{-p})\|\le |p|.
$$
All the units and their inverses have norm one. The comparison at level two
is `Twist.second_dist`.

Suppose a closed subring contains the $b_n$, $W_n$ and $W_n^{-1}$.
At each level, $w_n^{-1}$ is a fixed point modulo $p$ of
$$
 y\longmapsto W_n^{-1}(1-b_n y^p).
$$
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
$$
 0\longrightarrow A\longrightarrow B\oplus C\longrightarrow D
 \longrightarrow 0
$$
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
ultrametric and of characteristic zero, with $|p|<1$.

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
  of $p$ and $\delta=|p^{1/p^2}|$.

## The completed annulus and the last variable

[ChangedFamily](../LocalPerfectoid/Questions/Q02/ChangedFamily.lean) multiplies each
original overlap monomial by its finite product of correction factors.
Each factor has residue one. In any nonzero finite sum the perturbation
has norm strictly smaller than the largest coefficient, proving
[orthogonality](../LocalPerfectoid/Questions/Q02/Orthogonal.lean) without any uniform
bound away from one on the infinitely many factors.

Write $m_x$ for a changed monomial with first two exponents $(a,b)$
and put $h=a+b$. [AnnulusRing](../LocalPerfectoid/Questions/Q02/AnnulusRing.lean)
uses the closed span of $(m_x,d^{-h}m_x)$ in $D\times D$.
The two projections give the endpoint norms. The first is injective by
[coefficient uniqueness](../LocalPerfectoid/Questions/Q02/BoundaryCompletion.lean).
The normalised generators are scaled by $d^{\max(h,0)}$ and have
compatible roots. [Generation](../LocalPerfectoid/Questions/Q02/Generation.lean)
recovers every original monomial by induction on its finite support.

[Grading](../LocalPerfectoid/Questions/Q02/Grading.lean) takes the closed spans at a fixed
torus degree. [Earlier](../LocalPerfectoid/Questions/Q02/Earlier.lean) puts all earlier
corrections in degree zero, including their inverses by geometric
approximation. [LastIndex](../LocalPerfectoid/Questions/Q02/LastIndex.lean) removes the
largest assigned index from the support, factoring off its signed
power. Higher unassigned indices pose no problem. [Sheafy](../LocalPerfectoid/Questions/Q02/Sheafy.lean)
then supplies every field, ring, map and coefficient hypothesis.

The [separate tilted construction](Problem2Sheafy.md) studies the
optimal splitting constant and a dense proper image on the tilt.
The Lean counterexample uses a single scale and a bounded lift.
It establishes the negative answer at every prime without computing
the sharp constant. All cases of the question are stated together in
[Challenge.lean](../LocalPerfectoid/Questions/Q02/Challenge.lean).
