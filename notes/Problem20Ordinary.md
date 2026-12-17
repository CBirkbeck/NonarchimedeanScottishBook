# Problem 20 and the ordinary module topology

The [general result](Problem20Fibres.md) gives perfectoidness of the ordinary separated completion even for a non-Hausdorff finite Swan algebra. The Hausdorff case below also identifies the topology on the algebra itself.

Let $A$ be a complete Hausdorff perfectoid Tate ring at $p$, and let $B$
be a finite $A$-algebra with Hausdorff module topology. Then

$$B\text{ is perfectoid}\quad\Longleftrightarrow\quad B\text{ is Swan-seminormal}.$$

This is [Ordinary.perfectoid_iff](../LocalPerfectoid/Questions/Q20/SwanOrdinary.lean).
Completeness of the module topology follows from finiteness. There is no
projectivity or flatness assumption. The theorem covers $p=2$ and allows
$p$-torsion. The [forward implication](../LocalPerfectoid/Questions/Q20/SwanLimit.lean)
holds for every complete Hausdorff perfectoid Tate ring.

For the converse, let $B^+$ be the integral closure of $A^\circ$ in $B$.
Write $E$ for the separated completion of $B$ with respect to the lattice
$B^+$. By the [uniform completion theorem](../LocalPerfectoid/Questions/Q20/SwanGeneral.lean)
this is perfectoid. In the following argument we show that $B\to E$ is a
topological isomorphism. The finite module hypothesis is on $B$ itself.
In particular, when applying this argument to a Swan seminormalization, we
require that seminormalization to be finite with Hausdorff module topology.
The uniform completion theorem has neither requirement.

The Lean modules below are in [Q20](../LocalPerfectoid/Questions/Q20/).
The main new steps are the generic multiplier and the closed conductor
theorem. We give a separate argument at the end when $p$ vanishes in $B$.

## The generic multiplier

For a finite reduced algebra C into which the nonzero Tate ring R injects, assume
every algebraic residue field of R is perfect. Write O=R°. The theorem
`ScottishTwenty.Ordinary.multiplier_of_perfect_residue` produces s≠0 in R
and a finitely generated O-submodule of C containing s times every element
of C integral over O. The result is independent of completeness. The
specialization `multiplier p` uses the perfect residue fields theorem for
complete perfectoid Tate rings. The scalar can be a zero divisor.

### A basis and a unit discriminant on a principal open

This is the argument in `GenericBasis`, `GenericLocal`, `GenericDiscr` and
`GenericEtale`. Let R be a nonzero reduced commutative ring with perfect
residue fields at every prime. Suppose the reduced R-algebra C has a
finite generating list as an R-module.

Choose a shortest sublist v such that for some d ≠ 0 and each x in C, some
power of d carries x into the span of v. Such choices exist by taking
d = 1 and the full list. Given a relation ∑ aᵢ vᵢ = 0, multiplication
by aᵢ carries the whole span into the span omitting vᵢ. If d aᵢ ≠ 0,
the shortened list still qualifies using d aᵢ. Indeed, given dᵐ x in the
original span, (d aᵢ)ᵐ⁺¹ x is in the shorter span. Thus d aᵢ = 0 for
every i. Clearing denominators in any relation over R[1/d] and multiplying
by a power of d to obtain a relation over R proves independence on D(d).
The list is a basis there. This works without a finite presentation, and
does not require R → C to be injective.

Choose a minimal prime avoiding d, which exists by reducedness. The local
ring K there is reduced and zero dimensional, hence is the residue field,
which is perfect. Base change of C to K is a localization of C and thus
reduced. As a finite reduced algebra over a perfect field it is a product of
separable field extensions. The discriminant of our basis therefore maps
to a nonzero element of K. Write δ dᵐ = a in R[1/d] for this discriminant
δ and some a in R. Then a d ≠ 0 and δ becomes a unit on D(a d). The
basis still consists of the images of the chosen generators. The
discriminant criterion gives étaleness on that open.

### Bounding integral elements

Choose finite integral generators for the module by scaling. The generic
basis and discriminant arguments furnish a nonzero d and a sublist which
is a basis with invertible discriminant over R[1/d].

`TraceIntegral` proves integrality of the matrix trace over any reduced ring,
using all residue fields. The roots of the characteristic polynomial at
any geometric point are annihilated by the same monic polynomial over O
which annihilates the matrix. Numbering these roots with multiplicities
separately in each fibre therefore writes the trace as a fixed finite sum
of integral elements of a product of fields. Injectivity of the map to
that product reflects integrality.

`IntegralCoordinates` recovers the coordinates of an integral element by
applying the inverse trace matrix to traces of products with basis
vectors. `ClearIntegral` clears denominators simultaneously on a finite
list, with a factor in O mapping to a unit on the open. `CoordinatesAway`
applies this to the entries of the inverse trace matrix and to all the
basis coordinates of the original generators. Thus one scalar a makes
each localized coordinate of an integral element both integral over O
and represented by an element y of R.

For reduced rings every element vanishing after inverting d is annihilated
by d. Choose a unit multiple v of d in O. If F over O is monic and
annihilates the image of vy in the localization, then d F(vy)=0 in R,
so the monic polynomial XF annihilates vy already in R. Thus vy lies in O.
The same extra factor v makes the coordinate expansion an exact identity
in C because C too is reduced. `AwayBound` takes s=va, which is nonzero
since it maps to a unit in the nonzero localization.

## Closedness of the conductor

### Closed graph over a complete Tate ring

The map lifting lemma `GraphLift` takes a continuous injection f from
a complete Tate ring B to a normed ring E and a continuous additive map
s from a complete Hausdorff first-countable topological B-module X to E.
Suppose s is B-linear via f and its range lies in f(B). The submodule of
X × B cut out by s(x) = f(b) is closed, complete and first-countable.
Its projection to X is continuous and surjective. By the open mapping
theorem for Tate rings this projection is a quotient map, so the unique
additive lift X → B is continuous by composing with that projection.
The specializations to X = E and X = C₀(ℕ,E) use the action through f.

### The estimate for the conductor

Write $J$ for the conductor of $B$ in $E$. We first give the part of the
argument that applies to **any** continuous inclusion of complete Hausdorff
Tate rings $B\to E$ with $E$ uniform and $J$ radical. The inclusion need
not be known to induce the topology on $B$. We prove $J$ is closed in $E$.

Use a Tate gauge on $B$ and the spectral norm on $E$ normalized so that
multiplication by one chosen topologically nilpotent unit $\pi$ of $B$
scales both norms by $0<c<1$. Both norms are complete. In particular
$\|1\|_E\le1$. Below the norm with no subscript is the norm on $E$.

Say $x$ has bound $m$ if for every $z$ with $\|z\|\le1$ we have
$xz\in B$ and $c^m\|xz\|_B\le1$. The closed graph theorem above applied
to multiplication by $x$ gives some such $m$ for each $x\in J$. Indeed,
by continuity pick $m$ for which multiplication carries the ball of
radius $c^m$ into the unit ball of $B$, and use $\pi^m z$.

We claim a single bound works for the unit ball of $J$ in $E$. Otherwise,
for each $n\ge0$ take $x$ with $\|x\|\le1$ for which the least bound is
$m>4n+1$. Write $m=l+n+1$. Failure at $m-1$ supplies $z$ of norm at most
one with $c^{l+n}\|xz\|_B>1$. Put $y_n=\pi^l xz$. Thus

$$\|y_n\|\le c^{3n+1},\qquad y_n\text{ has bound }n+1,\qquad
\|\pi^n y_n\|_B>1.$$

For $i\le j$ and $\|t\|\le1$, use the bound on $y_i$ with the multiplier
$\pi^{-(3j+1)}y_jt$. This gives $\|y_i y_j t\|_B\le c^{3j-i}\le c^{i+j}$.
By symmetry this last estimate holds for all $i,j$.

For $\alpha\in C_0(\mathbb N,E)$ put $L(\alpha)=\sum_i \alpha_i y_i$.
This is a continuous $E$-linear map into $E$. For every $z\in E$ take
$k$ so that $c^k\|\alpha\|_\infty^2\|z\|\le1$. The double series for
$\pi^k L(\alpha)^2 z$ has terms in $B$ bounded by $c^{i+j}$ there.
It converges in $B$, and continuity identifies its image with the
indicated element of $E$. Dividing by $\pi^k$ shows $L(\alpha)^2\in J$,
so $L(\alpha)\in J$ by radicality. The second application of closed graph
now gives a continuous lift of $L$ to $B$. But the sequences supported at
$n$ with value $\pi^n$ tend to zero while their images $\pi^n y_n$ all
have norm greater than one in $B$. This proves the uniform bound.

If the bound is $N$, every $x\in J$ with $\|x\|\le c^{k+N}$ has
$\|x\|_B\le c^k$ by applying it to $\pi^{-k-N}x$ with multiplier one.
If $x_n\in J$ tends to $x$ in $E$, apply this to the differences of
$x_n z$ for any fixed $z\in E$. Their lifts are Cauchy in $B$ and
the limit maps to $xz$. Thus $x\in J$.

See [ConductorCost](../LocalPerfectoid/Questions/Q20/ConductorCost.lean),
[ConductorPairs](../LocalPerfectoid/Questions/Q20/ConductorPairs.lean),
[ConductorSum](../LocalPerfectoid/Questions/Q20/ConductorSum.lean),
[ConductorBound](../LocalPerfectoid/Questions/Q20/ConductorBound.lean)
and [ConductorClosed](../LocalPerfectoid/Questions/Q20/ConductorClosed.lean).

## The comparison through closed radical quotients

Let B be finite over a perfectoid Tate ring A. Equip B with any Tate
topology for which A→B is continuous. Write B⁺ for the integral
closure in B of A°, and π for a pseudouniformizer of A. Let f:B→E
be a map whose pullback of the zero-neighborhood filter has basis
πⁿ B⁺. This includes the canonical map to the separated completion
for the B⁺-topology.

For each proper closed radical ideal I in B put C=B/I and
R=A/(A∩I), with A∩I understood as an inverse image. These rings
carry the quotient topologies. The ideal A∩I is closed and radical,
so R is perfectoid by `perfectoid_radical_quotient`. Apply the
generic multiplier theorem to the injective finite map R→C. A
finite R°-span is bounded in C by continuity of R→C, boundedness of
R°, and boundedness of additive subgroups generated by bounded
sets. The image of B⁺ lies in the integral closure of R°. Thus some
s in A outside A∩I carries the image of B⁺ into a bounded subset of
C. Multiplying by πⁿ shows that b↦sb mod I tends to zero whenever
f(b) tends to zero. This is `Ordinary.quotient_tendsto`.

If B is reduced Hausdorff and f(b)=0 for some nonzero b, apply the
preceding assertion with I the annihilator of b. This ideal is
closed and radical. Apply the assertion to the constant sequence b.
As C is Hausdorff, sb=0 mod I. Then sb²=0 in B, so (sb)²=0,
contradicting s outside A∩I. This proves `Ordinary.faithful`.

Suppose f is injective and continuous with dense image, E is Tate and
reduced, B is complete and Swan-seminormal, and J is its conductor
in E. If x² belongs to J then for every y in E both (xy)² and (xy)³
come from B. Swan seminormality gives a simultaneous root in B,
which maps to xy by uniqueness in E. Thus J is radical.

Apply the closed conductor theorem to see that J is closed when
B and E are Hausdorff complete Tate rings and E is uniform. Suppose
J is proper. Apply the multiplier assertion to
I=f⁻¹(J). For each y in E choose a sequence bₙ with f(bₙ) tending
to y. The sequence sbₙ mod I is Cauchy by the assertion applied
to the differences indexed by ℕ×ℕ. The quotient B/I is complete
since B is a first-countable complete group. Take the image of
the limit in the Hausdorff quotient E/J. It must be f(s)y mod J,
so f(s)y belongs to the image of B. Hence f(s) belongs to J, a
contradiction. This proves `Ordinary.surjective`.

### Applying the comparison to the canonical map

For our $B$, the map $f:B\to E$ has the required pullback filter since
separated completion induces the original uniformity. The ring $B^+$
is the plus-ring of the finite Huber pair obtained from $(A,A^\circ)$
and is open for the module topology. This proves continuity of $f$.
Its image is dense by construction. The preceding argument gives a
bijection. The open mapping theorem then identifies the two topologies.
Transporting perfectoidness across this isomorphism finishes the proof.

See [SwanComparison](../LocalPerfectoid/Questions/Q20/SwanComparison.lean)
and [SwanOrdinary](../LocalPerfectoid/Questions/Q20/SwanOrdinary.lean).

## When p vanishes in B

Here the module topology need not be Hausdorff and B need only be
integral over A, provided the topology makes B a Tate ring. The
perfectoid base A may have mixed characteristic. If B is Swan and
p vanishes in B, its algebraic residue fields are perfect and B is
perfect by `perfectRing_of_residue_perfect`. The zero ring is immediate.

Let g be inverse Frobenius on B and write i:A→B. Surjectivity of
Frobenius on A° modulo p implies that g sends i(A°) into i(A°).
This set is bounded. For a pseudouniformizer π of A the map g∘i
sends π^(pn) A° into i(π)^n i(A°). These sets eventually lie in
every zero-neighborhood of B, proving continuity of g∘i. By the
module topology g itself is continuous. Both inverse identities
persist on the separated completion by density, which makes that
completion perfect and hence perfectoid. This is
`Ordinary.perfectoid_completion_charP`.

See [OrdinaryCharacteristic](../LocalPerfectoid/Questions/Q20/OrdinaryCharacteristic.lean). For finite algebras the [ordinary completion criterion](Problem20Unramified.md) combines with [unramifiedness](Problem20Fibres.md) to give the result in all characteristics.
