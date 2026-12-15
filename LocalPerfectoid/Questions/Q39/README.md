# Problem 39 — Bounded integral cohomology

Lean identifies the denominator colimit with alternating Čech cohomology of the affine blowup chart rings and proves a denominator-one test over coherent rings equivalent to annihilating each chart class after some refinement. Lean identifies the adic spectrum with compatible special-fibre centers, compares integral stalks modulo powers and proves the degree-zero comparison. The positive-degree comparison still requires a cohomological argument.

See the [proof guide](../../../notes/SevenQuestions.md) for the hypotheses and the remaining steps.

[Challenge.lean](Challenge.lean) states the comparison proved in [Solution.lean](Solution.lean) by `ScottishBook.Question39.solution`.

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
- [Transfer.lean](Transfer.lean) proves explicit torsion bounds for the algebraic levels. The transfer theorem uses comparison modulo $\pi$ up to the requested degree, surjectivity in degree zero and elementwise torsion in positive degrees. [Pullback.lean](Pullback.lean) proves naturality for the pullback on sheaf cohomology. The comparison of positive-degree cohomology groups remains open in Lean.

Build with `lake build LocalPerfectoid.Questions.Q39.Solution` from the repository root.

[All forty questions](../README.md) · [Statement scope](../../../STATEMENTS.md)
