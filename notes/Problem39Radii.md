# Problem 39 at arbitrary positive polyradii

Let K be a complete nontrivially valued nonarchimedean field. Let B be
a complete ultrametric normed K-algebra admitting a continuous surjection
from the algebra of restricted power series in finitely many variables
with arbitrary positive real radii. Fix any plus-ring and any integer j ≥ 0.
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
