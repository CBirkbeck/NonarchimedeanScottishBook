# Problem 39 at arbitrary positive polyradii

Let K be a complete nontrivially valued nonarchimedean field. Let B be
a complete ultrametric normed K-algebra admitting a continuous surjection
from the algebra of restricted power series in finitely many variables
with arbitrary positive real radii. Fix any plus-ring and any integer j ≥ 0.
The [canonical version](#one-refinement-in-the-canonical-subring) below recovers a subring from the abstract ring alone. We first give the test in a bounded model.

Take **any** open bounded subring R of B. There is no reducedness,
coherence or finite presentation assumption on R.

[RadiusEquations.lean](../LocalPerfectoid/Questions/Q39/RadiusEquations.lean)
proves the equivalence of the following conditions.

1. In each degree from 1 through j the cohomology of the integral
   structure sheaf on the adic spectrum is killed by a topologically
   nilpotent unit.
2. There exists w in R invertible in B such that for every nonempty
   finite list g in R generating the unit ideal in B, there exists
   one nonempty finite list h in R generating the unit ideal in B
   for which the equations below have solutions for all cycles in all
   the specified degrees.

For degree i, take any alternating array x of arity i+1 with entries
in the (i+1)st power of the ideal of g in R, with weighted differential
zero. The weights in the differential are g itself. We require an
alternating array y of arity i with entries in the ith power of the ideal
of the full product list gh, satisfying

    (∂_{gh} y)(t) = w (∏ₐ h((t a)₂)) x(pr₁ ∘ t).

Both exponents are one. In characteristic two, alternation includes
vanishing at repeated indices. See [the formal definition](../LocalPerfectoid/Questions/Q39/PlusCriterion.lean).
Neither list has a prescribed length.

There is also an intrinsic test using **only the abstract ring B and j**.
In [RadiusIntrinsic.lean](../LocalPerfectoid/Questions/Q39/RadiusIntrinsic.lean),
`radius_intrinsic` uses the same criterion as in the
[strict case](Problem39Intrinsic.md), and `radius_intrinsic_finite` uses
the finite-family equations at denominator one in the subring recovered
from B by the unit test. These criteria are preserved by every abstract
ring isomorphism. The recovered ring can be unbounded, so we treat the
isolated components separately.

## Reduction to a coherent ring after scalar extension

Use the [weighted series construction](Problem32Radii.md) over a
rational complement to the divisible hull of the logarithmic value
group. The extended algebra C is strict and the constant inclusion
is isometric. The coefficient projection splits this inclusion as a
continuous B-module map. This step only uses the nontrivial valuation
on K. It does not require perfectoidness.

A continuous bounded retraction extends coefficientwise to the
unit-radius Gauss algebras. If an ideal extends upstairs, contracting it
gives back the ideal, by applying the retraction to finite sums of
products. Thus noetherianity descends at each number of variables.
This proves strong noetherianity and hence sheafiness for the original
B in [RadiusStrong.lean](../LocalPerfectoid/Questions/Q39/RadiusStrong.lean).

Use an integral Tate presentation upstairs to obtain an open bounded
coherent subring S of C. First take R to be the contraction of S to B.
This is an open bounded subring by the isometry.

## A finite-rank approximation of the constant-coefficient pairing

Let K be any nontrivially normed field, B a complete ultrametric normed
commutative K-algebra, I a rational vector subspace of the reals, and S
an open subring of the Laurent extension of B of bounded norm C.
Contract S to R in B. Take ε>0 so the ε-ball in the Laurent extension
lies in S and choose δ>0 with δ C<ε. A scalar multiple of the ith
coefficient with multiplier of norm at most δ exp(i) then maps S into R.

Take b in K of norm >1 and a nonzero scalar a with norm less than both 1
and δ/‖b‖. For each i choose an integer n with
‖b‖ⁿ ≤ exp(i) < ‖b‖ⁿ⁺¹. The multipliers a/bⁿ for coefficient −i and
a bⁿ for coefficient i satisfy the preceding bounds. Their product is a²
independently of i. Thus the linear form L given by a² times coefficient
zero takes values in R and sends one to an ambient unit.

Given an ambient unit d in R, the preimage of R under d⁻¹L on the full
Laurent extension is a neighbourhood of zero. Truncate the Laurent
expansions of any finite family simultaneously, leaving errors so small
that their products with arbitrary first factors in S belong to that
neighbourhood. On the finite truncation, applying L to a product is the
sum of products of the two scaled coefficient forms above. The remaining
error lies in dR. All coefficients of the finite-rank approximation are
R-linear.

The theorem is ScottishThirtyNine.Charts.Affinoid.finite_pairing. It does
not use completeness or an ultrametric hypothesis on K.

## A uniform scalar for generation at level one

Fix a list f over R generating the unit ideal of B. Its ideal I in R
contains some d invertible in B, by clearing denominators. For a cycle
of arity k+1 at level one, divisibility of all entries by d^(k+2)
implies the class is zero. Indeed divide by d. Regularity of d ensures
the result is still alternating and closed, and the entries are in
I^(k+1). The ideal I kills the level by insertion. This is
[SmallCycles.lean](../LocalPerfectoid/Questions/Q39/SmallCycles.lean).

By coherence, choose finitely many generating cycles over S. The
pairing approximation for their entries modulo d^(k+2) takes a common
finite family of linear forms Pᵢ,Qᵢ. Extend any cycle over R and write
it as a linear combination of the chosen cycles over S. Applying L to
the entries multiplies the original cycle by L(1). For a summand az,
replace its projected entries L(az) by the sum of Pᵢ(a)Qᵢ(z).
Every projected array Qᵢ(z) is an integral cycle by R-linearity.
The error is zero in level cohomology by the preceding paragraph.
Thus the finite family of Qᵢ(z) generates a submodule containing
L(1) times the entire level. This is [ProjectionSpan.lean](../LocalPerfectoid/Questions/Q39/ProjectionSpan.lean).

The finite-family theorem below supplies one refinement for the
resulting finite sets of classes together in all requested degrees.
Linearity handles their spans. The cost L(1) in the final multiplier
is independent of the source list and the degree. The precision d^(k+2)
may depend on both. In particular this argument needs no stabilization
bound on any graded resolution.

### Independence of the bounded model in the equation test

`ModelEquations.lean` imports `Q39.PlusCriterion`.
`ScottishThirtyNine.Charts.Change.change_unitEquations` proves that the
simultaneous exponent-one equation test in degrees 1 through j is the
same for any two open bounded subrings R and T of a Tate ring B. The
proof requires neither coherence nor completeness.

Choose units u, v of B with u in T, v in R, uT contained in R, and vR
contained in T. Powers of pseudo-uniformizers in the respective models
work by boundedness and openness. The algebraic lemma
`unitEquations_transfer` works with just these two inclusions and units.
Starting with the test over R with multiplier w, use uvw for T. For a
list g over T, apply the test over R to ug and let h be the auxiliary
list it supplies. The auxiliary list for g is uvh.

For a cycle x of arity k over g, multiply x by u^(k+1). Each entry is
a sum of words in g of length k. Apply u once to each letter and once
to its scalar coefficient, so the result has entries in the kth power
of the ideal of ug over R. Alternation is preserved, and the differential
acquires the additional factor u. Obtain a primitive y over the product
list (ug)h by the test. The product list g(uvh) equals v times (ug)h,
so v^k y is an admissible primitive of arity k−1 over the new product.
Its differential has scalar factor v^(k+1) w u^(k+1), exactly uvw times
the k factors uv from the new auxiliary list. This keeps the multiplier
independent of k and the auxiliary list independent of both k and x.

### Finite families at exponent one without coherence

For an arbitrary commutative ring R, elements π and w of R, and a degree bound j, take any admissible list g and any finite family of cycles indexed by a, of degrees k(a) between 1 and j. Each cycle is an alternating array of arity k(a)+1 with entries in (g)^(k(a)+1), closed for the weighted differential with weights g. There must exist one admissible list h, allowed to depend on this family, such that for each a the array

    t ↦ w (∏ᵦ h((t β)₂)) xₐ(pr₁ ∘ t)

is the weighted differential for gh of an alternating array of arity k(a) with entries in (gh)^k(a). The target uses the entire product list. Both exponents are one.

In `Charts.point_iff_finite_equations` this condition is equivalent to `PointTest` with the same scalar w. First realize the given classes on the charts and collect their individual vanishing refinements by products. Vanishing in the denominator colimit gives a finite exponent for each class on this common refinement. Raise to the maximum and use the diagonal list and the integral prism argument on each cycle. All the indices of the final product depend only on the common refinement and the common exponent. Conversely, a class at any exponent m becomes a level-one cycle on the diagonal list. Apply the hypothesis to this singleton, read its primitive back on the constant words, and pass to chart cohomology. No cancellation of entries, coherence, finite presentation or stabilization theorem is required. The extra uniformity of choosing h before seeing *any* of the cycles remains available over coherent rings.

For a complete Hausdorff Tate ring B with open subring R of power-bounded elements and sheafy analytic presheaf, `power_iff_finite_equations` identifies annihilation by a given power π^N on positive integral cohomology through degree j with this finite test at w = π^N. This includes N = 0. The proof uses the existing geometric comparison `Thick.range_iff_point` and therefore does not lose a power of π.

To forget the chosen pseudouniformizer, let g and h generate the unit ideal in B and let the single scalar w be any element of R invertible in B. The condition only uses the inclusion R ⊂ B. By `pair_iff_unitFiniteEquations`, for a complete Hausdorff sheafy Tate pair, this test can be written in any open subring of power-bounded elements, including the given plus ring. The scalar is common to all lists and cycles. There is no coherence, strong noetherianity, or affinoid presentation hypothesis.

For a possibly nonreduced Tate affinoid B over a complete nontrivially valued nonarchimedean field, use the previously constructed subring `Intrinsic.Model` of B. The model is open and is determined by the abstract ring. Its isolated field components may contain unbounded elements, so the reduction to this model uses the earlier intrinsic comparison first. Then `Intrinsic.criterion_iff_finite` replaces the arbitrary-denominator test within the model by the finite-family equations at exponent one. The resulting `Intrinsic.FiniteCriterion` is invariant under arbitrary abstract ring isomorphisms even without topologies, by transporting the source cycles backwards and the primitives forwards. `Intrinsic.bounded_iff_finite` identifies it with bounded integral cohomology on the affinoid.

### The intrinsic unit test at arbitrary positive real radii

Let \(B\) be a Banach quotient of a weighted polydisc over a complete
nontrivially valued nonarchimedean field \(K\). We use a continuous
surjection of Banach algebras, allowing any positive real polyradius.
Suppose here that \(B\) is a domain.

**Finite boundary.** There is a finite nonempty set \(V\) of
multiplicative nonarchimedean norms on \(B\) such that
\[
 x\in B^\circ\iff (\forall v\in V)\ v(x)\leq 1,\qquad
 x\in B^{\circ\circ}\iff (\forall v\in V)\ v(x)<1.
\]
To see this, first consider a strict affinoid domain \(D\) over a field
\(L\) as above. Choose a finite injective Noether normalization from a
Tate algebra \(T\) to \(D\). For \(F=\operatorname{Frac}(T)\) with
its Gauss norm and \(E=\operatorname{Frac}(D)\), the minimal polynomial
formula for the supremum seminorm on \(D\) gives the spectral norm of
\(E/F\). Indeed the coefficients over \(T\) give the same minimal
polynomial over \(F\) by integral closedness of \(T\), and the Gauss
norm computes their supremum norms.

The field \(F\) may be incomplete. Embed a finite normal closure of
\(E/F\) in an algebraic closure of the completion of \(F\). Pull back
the multiplicative spectral norm over this complete field, conjugate
by all automorphisms of the normal closure over \(F\), and restrict
to \(E\). The maximum of this finite nonempty family gives the
spectral norm by the spectral norm formula for finite normal extensions.
This works in the inseparable case too.

For an arbitrary nonzero strict affinoid, take the union of these
families over its minimal prime quotients. The maximum computes the
supremum seminorm, and each seminorm is nonzero on every regular
element. Now apply this to the strict Laurent extension of \(B\)
used in Problem 32. The constant inclusion preserves regular elements
by multiplication on coefficients. The inclusion is isometric, so
it preserves and reflects boundedness of the sequence of powers
and convergence of this sequence to zero. Pullback gives the asserted
family, even when the Laurent extension has several minimal primes.

**Separation.** Suppose \(1-z\) is invertible in \(B\), no member
of \(V\) takes value one at \(z\), and \(v(z)>1\) somewhere. Write
\(a=(1-z)^{-1}\). Since \(a-1=za\), ultrametricity gives
\[
 (v(a),v(a-1))=
 \begin{cases}(1,v(z))&v(z)<1,\\(1/v(z),1)&v(z)>1.\end{cases}
\]
Thus \(a\) is power bounded and \(a^2-a\) is topologically nilpotent.
The Henselian pair \((B^\circ,B^{\circ\circ})\) lifts this approximate
idempotent to an idempotent of \(B^\circ\). It is zero or one since
\(B\) is a domain, and the second option is excluded at the given
exterior value. Hence \(a\) is topologically nilpotent and \(v(z)>1\)
everywhere. Also \(1-a\) is a unit, so \(z\) is a unit.

**Application.** Let \(N=|V|\). Fix a nonzero topologically nilpotent
element \(c\). If some \(v(x)>1\), then for any unit \(b\) one can
choose \(m>0\) so large that
\(v(c^{i+1}b x^m)>1\) for all \(0\leq i\leq N\). For each
\(w\in V\) the sequence of values at these elements is strictly
decreasing, so for some \(i\) no member of \(V\) takes value one.

When \(B\) is not a field, choose \(c\) to be a nonzero nonunit
scaled by a power of a pseudo-uniformizer. If the algebraic test
`UnitBound x` holds, use the unit \(b\) it provides for the finite
list \(c,c^2,\ldots,c^{N+1}\). The chosen \(z=c^{i+1}b x^m\)
has invertible complement. Separation forces \(z\) to be a unit, a
contradiction. Conversely, for power-bounded \(x\), rescale any finite
list by a sufficiently high power of a pseudo-uniformizer to make each
entry topologically nilpotent. This remains true after multiplication by
any positive power of \(x\), proving the test.

When \(B\) is a field, take \(c\) to be a pseudo-uniformizer and
\(b=1\). The chosen \(z\) differs from one, so separation applies
again. It follows that \(w(x)>1\) for every \(w\in V\) whenever this
holds at a single member. Hence any member of \(V\) alone detects
power boundedness. This also covers affinoid fields of non-strict
radius which need not be finite over \(K\).

The checked statements are `Intrinsic.radius_boundary`,
`Intrinsic.radius_unitBound_iff`, and `Intrinsic.radius_field`.

### Minimal components, including nilpotent thickenings

For any noetherian Tate ring B, an element x is power-bounded precisely when all its images in the minimal prime quotients are. The argument in `Intrinsic.powerBounded_iff_minimal` does not require closed ideals, separatedness or completeness.

Say that x has bounded representatives modulo I if xⁿ ≡ yₙ mod I for a bounded sequence y. Power-boundedness in B/I gives such representatives by scaling the powers into the open image of one ring of definition, and then dividing back by the fixed unit. Suppose we have bounded representatives y modulo I and z modulo J. Put δₙ = x yₙ − yₙ₊₁ in I. Modulo IJ one has

    (xⁿ⁺¹ − yₙ₊₁) xᵐ ≡ (xⁿ − yₙ) xᵐ⁺¹ + δₙ zₘ.

At n = 0 the initial term is represented by (1 − y₀)zₘ. The additive subgroup generated by all these initial terms and correction terms is bounded, by nonarchimedeanity. Taking m = 0 and adding back yₙ gives bounded representatives modulo IJ. The product of the finitely many minimal primes lies in the nilradical, hence a power of that product is zero. Repeated application gives the result.

For a continuous Banach quotient of a polydisc of any positive radii, every ideal is closed by pulling it back to the polydisc and using the open mapping theorem. The quotient presentation has the same radii. Its quotient norm induces the quotient topology definitionally. `projected_model_of_unitBound` now reduces the intrinsic-model theorem to the unit-bound test on nonfield minimal components, with no restriction on the nilpotents of B.

### Isolated field components

Let e be the idempotent supported precisely on the maximal minimal
primes. On the projected ring, where eB is unconstrained, multiplication
by e kills positive chart cohomology by individual power torsion.
On the power-bounded ring the same vanishing needs proof. For each
isolated component select the norm provided by the field case. On
that field take a list member of maximum norm. Its value is nonzero
by admissibility. Insertion at that index contracts the numerator
complex after multiplication by the corresponding denominator.
The coefficient needed to divide out this denominator can be chosen
on the given component, vanishing on all other minimal components.
After multiplication by a word of the required length it is power
bounded by maximality and the minimal-component criterion.

Subtract this contribution and repeat over the finite support. The
remainder vanishes on every minimal component and hence remains power
bounded after division by any ambient unit. The level annihilator
therefore kills its contribution. This argument in
[FieldSupport.lean](../LocalPerfectoid/Questions/Q39/FieldSupport.lean)
handles nilpotents without a reduction step on the adic space.
The two models now give the same test by the change-of-model argument
in [Intrinsic.lean](../LocalPerfectoid/Questions/Q39/Intrinsic.lean).

## One refinement in the canonical subring

[CanonicalEquations](../LocalPerfectoid/Questions/Q39/CanonicalEquations.lean) proves the same simultaneous criterion directly in the subring $R$ determined by the abstract ring $B$. Namely, $x\in R$ if its image in every nonfield minimal component passes the [unit test](../LocalPerfectoid/Questions/Q39/UnitBound.lean). For each finite list of coefficients $c_i$ in that component there must be a unit $b$ making every $1-c_i b x^m$ invertible for every $m>0$. There is no condition at isolated field components. This subring can be unbounded.

Choose $w\in R$ invertible in $B$. For every nonempty finite list $g$ in $R$ generating the unit ideal of $B$, choose one such auxiliary list $h$ in $R$. The equations at the start of this note must hold for every cycle and every degree from $1$ through $j$ with this same $h$. The order of the choices is essential. This criterion uses neither a presentation nor a choice of norm or plus ring. It is equivalent to bounded annihilation of the actual cohomology groups. In the reverse direction it immediately implies the intrinsic finite-family criterion. Here is the proof of necessity.

### Reducedness after strictification and uniformity at arbitrary radii

Let $B$ be a Banach quotient of a polydisc with arbitrary positive real
radii over a complete nontrivially valued nonarchimedean field. Let
$D=\mathrm{Series}(B,I)$ be the weighted Laurent extension used for
strictification. Thus $B\to D$ is isometric on constants and $D$ is
strict affinoid over the enlarged ground field.

For every maximal ideal $m$ of $D$, give $E=D/m$ its spectral norm over
the enlarged ground field. This finite field extension is complete.
The composite $B\to D\to E$ is contractive by the point norm bound.
It therefore extends coefficientwise to a map
$D\to\mathrm{Series}(E,I)$. The latter algebra has a power-multiplicative
norm by the ordered leading term argument of Problem 32. Ties of weights
are allowed, including those created by the field extension.

If $f\in D$ is nilpotent its image vanishes in this target. Coefficient
extraction commutes with the extension, by continuity from finite sums.
Thus every coefficient, viewed as a constant in $D$, belongs to every
maximal ideal of $D$. By the strict affinoid Nullstellensatz it is
nilpotent in $D$, hence in $B$ by injectivity. For reduced $B$ all
coefficients vanish, so $f=0$. This proves reducedness of the specific
strictification without assuming geometric reducedness of $B$.

The strict affinoid theorem now gives uniformity of $D$. Every
power-bounded element of $B$ maps to one in $D$, so the isometry on
constants gives a common norm bound on $B^\circ$. Hence $B$ is uniform.

### Lifting cycles through an infinitely divisible kernel

Let $\phi:R\twoheadrightarrow S$, let $d$ belong to the list ideal $I$
and assume $d$ and $\phi(d)$ are regular. Suppose each kernel element
is divisible by every power of $d$. Lift the entries of an alternating
array of arity $k$ from $\phi(I)^k$ to $I^k$ on strictly increasing
tuples and extend by signs, with repeated labels set to zero. This
preserves the equations of alternation even in characteristic two.

If $e$ is any closed alternating kernel array of arity $k+1$, write
$e=dz$. Regularity upstairs implies $z$ is closed and alternating.
Regularity downstairs forces $z$ to lie in the kernel as well, hence
its entries belong to $I^k$. For $d=\sum_i c_i g_i$, the array
$\sum_i c_i\,\iota_i z$ lies in the kernel and has differential $e$
by the insertion identity. Applying this to the differential of a lifted
array and subtracting the resulting primitive gives a cycle lifting the
original cycle. The same kernel calculation lifts a boundary equation
with fixed closed right-hand side.

### Removing nilpotents

For a noetherian Tate ring $B$ and a nil ideal $I$, the power-bounded subring of $B/I$ is the quotient of $B^\circ$ by $I$. Indeed every lift of a power-bounded element passes the test at each minimal component, since $I$ lies in every minimal prime. A generating list modulo $I$ still generates the unit ideal upstairs because a lift of $1$ is invertible. In the model the list ideal contains an ambient unit $d$ by clearing denominators. Division by $d$ inside $B$ preserves the ideal $I$. Thus the kernel has precisely the divisibility needed above.

[NilComparison](../LocalPerfectoid/Questions/Q39/NilComparison.lean) proves both directions for finite families. Lift the cycles of a downstairs family before choosing an upstairs refinement. For the other direction reduce the cycles, lift the chosen auxiliary list and correct each primitive by the kernel calculation. For complete normed noetherian Tate rings with a closed nil ideal and sheafy presentations upstairs and downstairs this proves equivalence of bounded annihilation in the two spaces, even with unrelated integral subrings.

For an affinoid of arbitrary radii the nilradical is closed and the quotient is again affinoid of those radii. On the reduced quotient the power-bounded subring is open and bounded by uniformity. Hence the bounded-model theorem gives a single list for all cycles on the quotient. [Lifting the primitives](../LocalPerfectoid/Questions/Q39/ReduceEquations.lean) keeps that list fixed, proving the simultaneous equations in $B^\circ$.

### Restoring the isolated components

The canonical subring consists of the $x$ with $(1-e)x\in B^\circ$ for the isolated-component idempotent $e$. Replace each $g_i$ by $(1-e)g_i+e$ and apply the power-bounded theorem once to that list. The new list still generates the unit ideal in $B$. Multiplying the original cycle by $1-e$ gives the required integral cycle for the new list. This follows by multiplying each letter and coefficient in a word expansion by the idempotent $1-e$. The same operation returns a primitive on this summand.

On the other summand, the product-list ideal in $R$ contains $e$. Indeed its extension to $B$ contains $1$ and all coefficients multiplied by $e$ belong to $R$. Insertion now gives the missing primitive. [ProjectedEquations](../LocalPerfectoid/Questions/Q39/ProjectedEquations.lean) adds the two primitives without changing the list, the multiplier or the exponents. All constructions work in characteristic two.
