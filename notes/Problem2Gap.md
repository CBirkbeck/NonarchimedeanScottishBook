# Problem 2. A gap in the norm of Laurent splitting

The nonsheafy [examples](../SCOPE.md) do not settle sheafy descent in mixed
characteristic. This note gives a positive result with a numerical hypothesis
and a restriction on possible counterexamples. The estimates below are in
prose. In particular **no unconditional mixed-characteristic descent theorem
is claimed**.

## The statement

Let $A$ be a complete Hausdorff sheafy Tate ring with
a finite rational cover by affinoid perfectoid rings at the same prime $p$.
Fix a topologically nilpotent unit $t$ and $0<q<1$. Use spectral norms
in which $t$ scales by $q$ on every chart. Put $\rho=\|p\|_A$.
It is less than one since $p$ is topologically nilpotent on the cover.
We treat $\rho>0$, the characteristic-$p$ case following from unique roots.
Over a Tate $\mathbf Q_p$-algebra take $t=p$ and $q=p^{-1}$. Write $C^i$ for the product of the rings
on strictly increasing $(i+1)$-fold intersections, with the maximum norm,
and $d_i$ for the alternating Čech maps. Set
$$
 L_i=\sup_{0\ne z\in\ker d_i}\ \inf_{d_{i-1}b=z}
             \frac{\|b\|}{\|z\|}\qquad (i=1,2)
$$
with empty supremum zero. These are finite by Čech acyclicity and open
mapping. The norms need not take values in the scalar value group.

**Gap theorem.** If
$$
       L_1<\rho^{-p/(p-1)}\qquad\text{and}\qquad L_2<\rho^{-1},
$$
then $L_1\le1$ and $A$ is perfectoid. Conversely, if $A$ is perfectoid then both constants are at most one. For two charts the second condition
is automatic. More generally it is automatic when there are no nonempty
triple intersections.

Over $\mathbf Q_p$, for a simple Laurent cover with parameter $f$ and perfectoid sides, this says
that a nonperfectoid parent would force
$$
 \sup_{0\ne z\in A\langle f,f^{-1}\rangle}
 \frac{\inf_{z=b-c}\max(\|b\|,\|c\|)}{\|z\|}
                 \ \ge\ p^{p/(p-1)} ,
$$
where $b\in A\langle f\rangle$, $c\in A\langle f^{-1}\rangle$.
The estimate concerns the **spectral** norms, not quotient norms from
a chosen presentation. For example, at $p=2$ any uniform splitting
constant strictly below four suffices.

## 1. Why the two sheafy variants agree here

For each rational $V$ of the presentation, the sheaf property identifies
its ring with the equaliser on the intersections with the given charts.
These intersections and their overlaps are rational in perfectoid affinoids,
hence uniform. The equaliser is a closed subspace of the finite product and
the identification is topological by open mapping. Its power-bounded
elements are bounded there, so $V$ is uniform. This proves stable uniformity,
also over a general Tate base using the Tate open mapping theorem. Conversely
stable uniformity implies sheafiness. The same reasoning identifies the
spectral norm on $A$ with the maximum of the chart norms, either by taking
power limits or by the spectral formula. In particular the extra word
“uniform” on a sheafy source with such a cover is redundant.

For these norms take the power limit of the gauge of $A^\circ$ by $t^n$
with weights $q^n$, and similarly on all rational charts. Uniformity gives
the topology and the unit ball is precisely the power-bounded subring.
Restriction preserves power-boundedness, so all restriction maps are
contractive. Multiplication by $t$ scales exactly. For Čech acyclicity see
[Kedlaya–Liu, Theorem 2.4.23 and Remark 3.6.27](https://arxiv.org/abs/1301.0792).
Compare [Mihara, Theorem 4.11](https://arxiv.org/abs/1403.7856)
for the almost acyclicity criterion over a perfectoid field. Here the
hypotheses permit a fixed loss strictly larger than one and do not require
a perfectoid ground field.

## 2. A local estimate at arbitrary real scale

In any nonzero perfectoid chart $B$ put
$\tau=\rho^{1/(p-1)}$. For $H>0$, $\|a\|\le H$ and any
$\tau^p<\eta<1$, there exists $b$ with
$$
 \|b\|\le H^{1/p},\qquad \|a-b^p\|\le\eta H. \tag{1}
$$
We spell out the scaling issue. Frobenius is onto $B^\circ/p$.
Indeed starting with surjectivity modulo the defining $\pi^p$, expand in
powers of $\pi^p$ with $p$th power digits. If
$a=\sum_{i\ge0}\pi^{ip}b_i^p$, then
$(\sum_i\pi^i b_i)^p-a\in p B^\circ$. After taking out $p$ the mixed
terms still form a convergent family since the multinomial coefficients
of mixed terms are divisible by $p$ and the powers of $\pi$ tend to zero.
This does not assume that $pB^\circ$ is closed.

There are units of $B$ scaling the norm exactly by every
$q^e$ for $e\in\mathbf Z[1/p]$. In fact apply the
[sharp approximation lemma](../LocalPerfectoid/Shared/SharpApproximation.lean)
to $t$ with the identity map, denominator $t$ and $k$ so large that
$\pi^k/t$ is integral, using a defining parameter $\pi$ with compatible
roots. It gives $y/t\in 1+\pi B^\circ$ where $y$ admits compatible roots
up to a power-bounded unit with power-bounded inverse. Such units act
isometrically. The sharp factor therefore scales by $q$, and each of its
$p^n$th roots scales by $q^{1/p^n}$ by power-multiplicativity. No common
system of roots on the different charts is required.

Fix a real $c_0$ with $\rho<c_0<\eta^{(p-1)/p}$. By dividing $a$ by the
$p$th power of a scaling unit of factor $s$ with
$H\le s^p<c_0H/\rho$, then taking a root modulo $p$ and scaling back, one
gets error at most $c_0 H$. The root has norm at most $H^{1/p}$ by
power-multiplicativity. To improve, if the current error is at most $eH$
with $e\le1$, use the same construction on that error at scale $eH$ and
add the correction to the root. The new relative error is at most
$$
 \max(c_0e,\rho e^{1/p})\le c_0e^{1/p}
$$
by the binomial formula. Starting at $e=1$ these bounds decrease to
$c_0^{p/(p-1)}<\eta$. This proves (1), also for finite products.

We use one elementary comparison. If $\|v\|,\|w\|\le H^{1/p}$ and
$z=v-w$, then
$$
 \|z^p-(v^p-w^p)\|\le \rho H^{(p-1)/p}\|z\|. \tag{2}
$$
Expand $(w+z)^p$. This bound retains the factor $\|z\|$ needed for the
larger threshold in degree one.

## 3. Improving the splitting constant

Take $\max(1,L_1)<M<\tau^{-p}$ and $L_2<N<\rho^{-1}$ with $N>0$.
Choose $\tau^p<\eta<1/M$. For any $x\in\ker d_1$ of norm $r>0$ the
componentwise power satisfies $\|d_1(x^p)\|\le\rho r^p$ by the triangle
cocycle identity and the binomial formula. This is an exact 2-cocycle,
so take $e\in C^1$ with $d_1 e=d_1(x^p)$ and $\|e\|\le N\rho r^p$.
For two charts simply use $e=0$.

Now $x^p-e=d_0 a$ with $\|a\|\le M r^p$. By (1) choose $b\in C^0$
with $\|b\|\le M^{1/p}r$ and $\|a-b^p\|\le\eta M r^p$.
Put $z=d_0 b$ and $\beta=\rho M^{(p-1)/p}<1$. Equation (2) gives
$$
 \|z^p-x^p\|\le
 \max\{N\rho r^p,\eta M r^p,\beta r^{p-1}\|z\|\}.
$$
If $\|z\|>r$ this is strictly smaller than $\|z\|^p$, impossible.
Thus $\|z\|\le r$. Applying (2) again, now to $z,x$, gives
$$
 \|x-z\|\le\max(N\rho,\eta M,\beta,\rho)^{1/p}r.
$$
The factor is strictly smaller than one and independent of $x$.
The error is still an exact cocycle. Iterate and sum in $C^0$ to obtain
an exact lift of norm at most $M^{1/p}r$. Consequently
$L_1\le\max(1,L_1)^{1/p}$ by letting $M$ decrease, so $L_1\le1$.
No attainment of a quotient norm was assumed.

## 4. Global roots and the global parameter

For $a\in A$ of norm $r>0$, take the local roots (1) at scale $r$ in
$C^0$. Their differences have norm at most
$\max(\eta,\rho)^{1/p}r^{1/p}$ by (2). Choose $\eta$ strictly between
$\tau^p$ and $\rho$. More precisely if $s$ denotes the norm of the
difference divided by $r^{1/p}$, then $s^p\le\max(\eta,\rho s)$.
Thus $s\le\max(\eta^{1/p},\tau)=\eta^{1/p}<\rho^{1/p}$.
Since $L_1\le1$ we can subtract a cochain of norm strictly less than
$\rho^{1/p} r^{1/p}$ with precisely these differences. The corrected
roots agree and give $b\in A$. The binomial formula gives
$\|a-b^p\|<\rho r$. In particular if $a$ scales the norm exactly by $r$
and is a unit, $b^p/a\in1+A^{\circ\circ}$, so $b$ is a unit scaling by
$r^{1/p}$. Starting at $t$ and iterating, obtain a global scaling unit
$w$ with $\rho<\|w\|^p<1$. Then $p/w^p$ is power-bounded. Applying the
same approximation to all $a\in A^\circ$ gives surjectivity modulo $w^p$
since $w$ scales exactly. Injectivity modulo $w$ follows from
power-boundedness of $z/w$ whenever its $p$th power is power-bounded.

## 5. The converse

Suppose $A$ is perfectoid. The scaling argument in §2 now gives a single
sharp scaling by $q$ on the entire cover, with compatible roots. Use the
corresponding element of the tilt as parameter. The standard tilting
theorem identifies the cover with a rational cover of the affinoid tilt,
preserving intersections. With these normalisations sharp preserves
spectral norms. Indeed for every rational power of the scaling parameter
with $p$-power denominator, divisibility in the integral ball is detected
after sharp by multiplicativity and the definition of the integral tilt.
These thresholds are dense. Choose a root $u$ of the sharp scaling unit,
with tilt $u^\flat$, so $\lambda=\|u\|$ satisfies $\rho<\lambda<1$.
On each chart the natural comparison is
$$
 (B^\flat)^\circ/u^\flat\simeq B^\circ/u .
$$
Indeed sharp is additive modulo $p$, surjective modulo $p$ by successive
Frobenius lifts, and its kernel modulo $u$ is detected by the norm.
Here we use the standard [tilting and rational localisation theorem](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/bhatt%2B.pdf)
for perfectoid Tate rings (Kedlaya, Theorems 2.5.1 and 2.5.3).

In the tilted Čech complex every positive-degree lifting constant is at
most one. Apply a finite open mapping bound to the $p^n$th powers of a
cocycle and take unique $p^n$th roots, which commute with the differential.
For an integral cocycle upstairs in the original complex, lift its reduction
modulo $u$ to an integral cochain in the tilt. Its differential has norm
at most $\lambda$, so subtract a tilted cochain of norm at most
$\lambda^{1/2}$ with that differential. The resulting integral cocycle
has a tilted primitive of norm at most $1+\epsilon$, for any $\epsilon>0$.
To reduce the primitive, first multiply the entire calculation by a global
tilted scaling unit of factor $s<1$ arbitrarily near one, choosing
$1+\epsilon<1/s$. Reduce, transport back, lift integrally and divide by
the corresponding sharp unit. The original cocycle has now been lifted
up to error at most $\max(\lambda^{1/2},\lambda/s)$ by a cochain of norm
at most $1/s$.

For a cocycle of arbitrary norm $r>0$, first divide by a global scaling
unit of factor in $[r,r/s)$. After rescaling back the relative error is
bounded by $\max(\lambda^{1/2}/s,\lambda/s^2)<1$ for $s$ sufficiently
near one, and the cost by $1/s^2$. Iteration and $s\to1$ prove the assertion.

## 6. Reduction of the remaining question

Every finite rational cover admits a refinement by a finite tree of
simple Laurent covers. Here are details to handle ties. Use the product
construction of [Kedlaya–Liu, Lemma 2.4.19](https://arxiv.org/abs/1301.0792).
For each cover member include its denominator in its tuple. Form all
products picking one entry from each tuple, keeping just the products
in which at least one denominator was chosen. At any point a maximum
over all products can be attained among the retained ones because some
original domain contains that point. These retained products generate
the unit ideal by the Banach spectrum test for proper ideals. On the
standard domain of a retained maximal product, every chosen factor is
maximal in its tuple since the product is nonzero. Hence this domain
lies in an original member. This is a standard rational refinement.

Rescale this finite list so that at each point at least one entry has
value strictly bigger than one, using a unit-ideal relation and a large
negative power of $t$. Split successively at value one. On each nonempty
piece the marked large entries are units there. Compare these by Laurent
splits of ratios, keeping one maximum after each comparison. Each leaf
lies in a standard domain, hence is perfectoid. If the root is
nonperfectoid, take a deepest nonperfectoid node. Both children are
perfectoid, so the two-chart bound applies to that node. This reduces
the open question to the existence of a Laurent split with perfectoid
sides and the large loss above. Ordinary strict exactness supplies a
finite bound only. It does not exclude this range.
