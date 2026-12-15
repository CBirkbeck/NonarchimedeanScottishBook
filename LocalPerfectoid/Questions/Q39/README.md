# Problem 39 — Bounded integral cohomology

Lean identifies the denominator colimit with alternating Čech cohomology of the affine blowup chart rings and proves a denominator-one test over coherent rings equivalent to annihilating each chart class after some refinement. Continuous center maps from adic domains onto the chart special fibres commute with faces and product refinements. The comparison with adic sheaf cohomology remains.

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

Build with `lake build LocalPerfectoid.Questions.Q39.Solution` from the repository root.

[All forty questions](../README.md) · [Statement scope](../../../STATEMENTS.md)
