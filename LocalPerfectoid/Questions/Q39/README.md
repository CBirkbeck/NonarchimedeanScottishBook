# Problem 39 — Bounded integral cohomology

**Status:** partial. Boundedness through degree $j$ depends only on the abstract ring, and `ring_criterion` in [Solution.lean](Solution.lean) gives an explicit test. The test writes out Čech cohomology on product refinements in a subring recovered from units of the ring. It is not a structural condition generalizing seminormality, which is the answer for $j=1$. The separate statement `intrinsic` only asserts that some isomorphism-invariant condition works.

Lean characterizes bounded integral adic cohomology through any prescribed degree by simultaneous denominator-one equations in the canonical subring determined by the abstract commutative ring. This works at arbitrary positive polyradii, with nilpotents, isolated field components and any plus ring. For each source list one auxiliary list works for all cycles in all requested degrees. The same equations also work in the power-bounded subring and in any open bounded subring. Lean proves invariance under abstract ring isomorphisms, uniformity for reduced affinoids of arbitrary radii and invariance of bounded annihilation under closed nil thickenings of noetherian complete normed Tate pairs with sheafy presentations. The finite-family criterion applies to every complete Hausdorff sheafy Tate pair without coherence.

[The canonical simultaneous criterion](CanonicalEquations.lean) uses only the abstract ring $B$ and the upper degree $j$. In the unique subring defined by the unit test on the nonfield minimal components, choose one scalar invertible in $B$. For each finite source list generating the unit ideal of $B$, one auxiliary list works for **all** cycles in degrees $1$ through $j$, with both exponents one. This includes nonreduced affinoids of arbitrary positive polyradii. The [proof](../../../notes/Problem39Radii.md#one-refinement-in-the-canonical-subring) establishes invariance of bounded annihilation under closed nil thickenings and treats isolated field components by insertion.

[The arbitrary-radius theorem](RadiusIntrinsic.lean) proves the same abstract-ring criterion for continuous Banach quotients at any positive real polyradii. It includes nonreduced algebras and isolated field components. The [proof](../../../notes/Problem39Radii.md#the-intrinsic-unit-test-at-arbitrary-positive-real-radii) uses a finite family of multiplicative norms on each domain component and lifts approximate idempotents. The intrinsic finite-family version also has both denominators one.

For [arbitrary positive polyradii](../../../notes/Problem39Radii.md), [radius_equations](RadiusEquations.lean) proves the simultaneous denominator-one criterion in any open bounded subring. The field need only be complete, nontrivially valued and nonarchimedean. The result includes singular and nonreduced algebras. One auxiliary list works for all cycles and all requested degrees for a given source list.

For every complete Hausdorff sheafy Tate pair, the [finite-family theorem](AdicFinite.lean) gives a denominator-one test in any open subring of power-bounded elements. Here the auxiliary list can depend on a specified finite family of cycles. No coherence assumption is needed.

See the [intrinsic test and proof](../../../notes/Problem39Intrinsic.md) and [proof guide](../../../notes/SevenQuestions.md).

## Intrinsic criterion

[Challenge.lean](Challenge.lean) states the cohomological question independently as `IntrinsicStatement`. It specifies multiplication on every open of the adic spectrum, then uses ordinary sheaf cohomology. [Solution.lean](Solution.lean) proves `ScottishBook.Question39.intrinsic` via the explicit `ring_criterion` and invariance theorem `criterion_congr`. The original finite-module comparison `solution` is also retained.

[UnitBound.lean](UnitBound.lean) characterizes power-bounded elements in a nonfield affinoid domain by testing units on a finite list of multipliers and all positive powers. [Interpolation.lean](Interpolation.lean) and [Coordinate.lean](Coordinate.lean) prove the polynomial and Gauss norm bounds. [Projected.lean](Projected.lean) recovers a subring from the nonfield minimal prime quotients. It allows every scalar on the other components. [Supports.lean](Supports.lean) and [Isolated.lean](Isolated.lean) explain why this leaves the bound unchanged, even with nilpotents. [Intrinsic.lean](Intrinsic.lean) proves the cohomological equivalence, and [ModelIso.lean](ModelIso.lean) and [UnitTestIso.lean](UnitTestIso.lean) prove invariance under arbitrary ring isomorphisms.

## Denominator one for integral adic cohomology

[AffinoidCriterion.lean](AffinoidCriterion.lean) proves `ScottishThirtyNine.Charts.Affinoid.bounded_iff_equations` for any surjection from a finite-variable Tate algebra onto a complete ultrametric normed algebra over a complete nontrivially valued nonarchimedean field. Take the image $R$ of the integral Tate algebra and a scalar $0<|\pi|<1$. For each finite nonempty list $f$ generating an ideal containing a power of $\pi$, one admissible list $h$ must work for every cycle in arities $2,\ldots,j+1$. The equations in [Equations.lean](Equations.lean) use the entire product list $fh$. The exponent on each denominator is one. The common annihilator $\pi^N$ is independent of $f$. The companion theorem `power_iff_equations` checks the equivalence for each proposed $N$.

[Affinoid.lean](Affinoid.lean) constructs $R$, proves coherence, supplies the topology and sheaf condition, and identifies its integral closure with the power-bounded subring. The space $X_R$ is the canonical adic spectrum. [AdicCriterion.lean](AdicCriterion.lean) works more generally for an open coherent subring of power-bounded elements containing the chosen ring of definition and a pseudouniformizer, when the rational sections form a sheaf.

[AnalyticArray.lean](AnalyticArray.lean) proves representation and detection on reductions modulo powers. [ComparisonTest.lean](ComparisonTest.lean) passes directly from these maps to the integral annihilator criterion. It does not need the hypothesis `ComparisonData` in the earlier integral approach.

## Independence of the plus-ring

[PlusCriterion.lean](PlusCriterion.lean) proves `Affinoid.plus_iff_equations` for every plus-ring, including higher-rank valuations, and `pair_independent` for any complete Hausdorff strongly noetherian Tate ring. [PlusStep.lean](PlusStep.lean) shows that a bound with exponent $N$ on either side implies the other with exponent $N+1$. For the canonical plus-ring the equivalence holds for the very same $N$.

[Shift.lean](Shift.lean) writes the chart test using the submodules generated by words in a list. [Stable.lean](Stable.lean) uses the finite module generated by integral coefficients and a common scaling to transfer a cycle after refinement. [Change.lean](Change.lean) transfers the primitive back. The resulting tests `Change.UnitTest` and `Change.UnitEquations` use the abstract ring inclusion alone and omit the pseudouniformizer.

## A test on the plus-ring

[PairTest.lean](PairTest.lean) proves `ScottishThirtyNine.Charts.Center.Fibre.bounded_iff` for an actual complete Hausdorff strongly noetherian Tate pair. Fix a pseudouniformizer $\pi$ in the plus-ring and a range of degrees $1,\ldots,j+1$. The required annihilators exist exactly when some $N$ passes [the following test](FixedTest.lean) on the plus-ring.

For every finitely generated ideal containing a power of $\pi$, use the special fibre and its sheaf of local fractions modulo $\pi^{N+1}$. Multiply each class in degrees $0,\ldots,j$ by $\pi^N$. In degree zero one may subtract a constant from the plus-ring. Each resulting class must vanish on some product refinement. [AlgebraicStep.lean](AlgebraicStep.lean) specifies the maps using only principal opens and maps of local rings. [Scalars.lean](Scalars.lean) identifies the action and constants under the comparison.

[Vanishing.lean](Vanishing.lean) proves the fixed-thickening argument. [Ordered.lean](Ordered.lean), [OrderedPullback.lean](OrderedPullback.lean) and [Leray.lean](Leray.lean) prove the comparison for covers with the indicated section isomorphisms and acyclic intersections. [Thick.lean](Thick.lean) and [ThickComparison.lean](ThickComparison.lean) give the corresponding alternating quotient complex, including degree zero. [TupleEquiv.lean](TupleEquiv.lean) verifies these hypotheses and compares the maps. [ArrayTest.lean](ArrayTest.lean) gives the resulting ring test in `ScottishThirtyNine.Charts.bounded_iff_arrays`. It uses the alternating complex on the chart rings reduced modulo $\pi^{N+1}$ before taking cohomology. In particular the right side needs no sheaves or topological spaces.

[AffineSheaf.lean](AffineSheaf.lean) and [Acyclic.lean](Acyclic.lean) compare the restriction of the local fraction sheaf to an individual chart with the affine structure sheaf. [Principal.lean](Principal.lean) gives acyclicity for intersections. [Power.lean](Power.lean) and [PowerSections.lean](PowerSections.lean) identify the blowup of an ideal with that of a positive power on these special fibres and sheaves. [TupleEval.lean](TupleEval.lean) and [TupleChart.lean](TupleChart.lean) therefore compute all the intersection sections using exactly the product denominators in the alternating complex.

## Further proofs

- [ThirtyNine.lean](ThirtyNine.lean)
- [ProductRefinement.lean](ProductRefinement.lean)
- [IntegralPrism.lean](IntegralPrism.lean)
- [Prism.lean](Prism.lean)

## From denominators to the chart test

- [Charts.lean](Charts.lean) and [Cech.lean](Cech.lean) construct the chart rings, restrictions and differential.
- [Alternation.lean](Alternation.lean) and [Cycles.lean](Cycles.lean) clear the equations on repeated indices, swaps, cocycles and primitives.
- [Cohomology.lean](Cohomology.lean) and [Comparison.lean](Comparison.lean) identify the colimit of the finite-level cohomologies with alternating chart cohomology.
- [Refinement.lean](Refinement.lean) proves naturality and the uniform test at one source level.
- [Finite.lean](Finite.lean) proves finite presentation over a coherent ring.
- [Diagonal.lean](Diagonal.lean) recovers arbitrary source levels by restricting to constant words.
- [Criterion.lean](Criterion.lean) proves `chart_iff_one` and `integral_criterion`. The chart test allows the auxiliary list to depend on the source exponent. The denominator-one test only uses exponent one for both lists. See [§5A](../../../notes/review/Problem39Modules.md#5a-a-test-at-denominator-one).
- [Further.lean](Further.lean) and [Pointwise.lean](Pointwise.lean) prove the equivalence even when each individual chart class has its own auxiliary list.
- [Equations.lean](Equations.lean) states the test using only arrays over the ring. The application to other groups in `bounded_iff` assumes both representability and detection of zero.

[Center.lean](Center.lean) constructs the center of an adic point on each affine chart. The maps are onto the special fibres, including on all tuple intersections. Every rational domain occurs in such a cover. The maps on prime spectra are compatible with the restrictions and product refinements in the chart complex.

## Geometric comparison

- [Limit.lean](Limit.lean) recovers the topological space from compatible primes in the special fibres. Every open cover admits a refinement by the full product of any prescribed admissible list with a new list.
- [Stalk.lean](Stalk.lean) maps local rings at centers to the integral presheaf stalk. Modulo $\pi^n$ every class comes from a three-generator chart, and the kernel is detected by a product refinement.
- [GlobalFunctions.lean](GlobalFunctions.lean) and [GlobalSections.lean](GlobalSections.lean) map the unaugmented degree-zero chart groups to global sections of the actual plus presheaf on a complete separated ring. These maps are injective, compatible with refinements and jointly surjective even at denominator one.
- [Transfer.lean](Transfer.lean) proves explicit torsion bounds for the algebraic levels. The transfer theorem uses comparison modulo $\pi$ up to the requested degree, surjectivity in degree zero and elementwise torsion in positive degrees. [Pullback.lean](Pullback.lean) proves naturality for the pullback on sheaf cohomology. The proof by a single thickening avoids an integral isomorphism in positive degrees.

## Ordinary integral sheaf cohomology

[StalkLimit.lean](StalkLimit.lean) realizes the quotient of the integral stalk by $\pi^n$ as a filtered colimit in commutative rings and additive groups. [DegreeZero.lean](DegreeZero.lean) gives the comparison maps into Mathlib's degree-zero cohomology, with linearity, injectivity, compatibility and joint surjectivity.

[Torsion.lean](Torsion.lean) proves elementwise torsion in positive degrees for a complete separated Tate ring with sheafy rational sections, in particular for a strongly noetherian one. [MayerVietoris.lean](MayerVietoris.lean) proves local vanishing and the binary induction. [Laurent.lean](Laurent.lean) and [TorsionTree.lean](TorsionTree.lean) use the rational refinements from Problem 9. [Clearing.lean](Clearing.lean) clears the denominators of the two ordinary section lifts by a common power. The exponent may depend on the class.

## A specified bound and comparison via thickenings

[Bockstein.lean](Bockstein.lean) proves that $\pi^N$ kills $H^{q+1}(\mathcal O^+)$ if and only if every class in $H^q(\mathcal O^+/\pi^{N+1})$ lifts integrally after reduction modulo $\pi$. In degree one [the integral lift](DegreeZero.lean) may be taken at denominator one. [Quotient.lean](Quotient.lean) uses the sheaf cokernel to identify the actual quotient-sheaf stalks with the filtered colimits.

[Fibre.lean](Fibre.lean) constructs the spaces at individual stages and proves the limit property in TopCat. [Opens.lean](Opens.lean) controls descent of compact opens. [Continuity.lean](Continuity.lean) proves a local-to-global comparison by Mayer–Vietoris and [Directed.lean](Directed.lean) passes to directed colimits with eventual exactness. [Inverse.lean](Inverse.lean) proves compatibility of pullback over opens with composition and connecting maps. [Projections.lean](Projections.lean) constructs the directed families of cohomology groups for systems of sheaves. [Descent.lean](Descent.lean) and [LocalStages.lean](LocalStages.lean) verify eventual Mayer–Vietoris exactness and the local hypotheses. [LimitCohomology.lean](LimitCohomology.lean) proves continuity for abelian sheaves from comparison on germs. [SpecialFibre.lean](SpecialFibre.lean) supplies the projection system for the blowups.

[GermMap.lean](GermMap.lean) glues compatible maps from local formulas on stalks. [ExactStages.lean](ExactStages.lean) reduces integral comparison to one reduction given degree-zero surjectivity and elementwise torsion on both sides. [LiftChart.lean](LiftChart.lean), [Successive.lean](Successive.lean) and [Divide.lean](Divide.lean) give a direct test for the annihilator in the integral chart complex by lifting on a single thickening. [ZeroExtend.lean](ZeroExtend.lean) represents integral sections above any prescribed list. [ZeroCoh.lean](ZeroCoh.lean) compares their reductions in degree zero.

## Comparison modulo powers

[ModelSheaf.lean](ModelSheaf.lean) constructs the sheaf of local fractions modulo $\pi^n$ on each special fibre and identifies its stalks. [Transition.lean](Transition.lean) proves compatibility of the pullback maps. [ChartSection.lean](ChartSection.lean), [Residue.lean](Residue.lean) and [AnalyticMap.lean](AnalyticMap.lean) construct the actual map to the analytic quotient sheaf. [Detect.lean](Detect.lean) uses a three-generator ideal to lift a germ or detect its vanishing on a product refinement.

[Modulo.lean](Modulo.lean) proves the resulting direct-limit isomorphism in every degree. Its source uses sheaf cohomology of the special fibres with the indicated local fractions. Its target uses the sheaf cokernel on the adic spectrum. This comparison does not assume a prior cohomological comparison or acyclicity of the model charts.

Build with `lake build LocalPerfectoid.Questions.Q39.Solution` from the repository root.

[All forty questions](../README.md) · [Statement scope](../../../STATEMENTS.md)
