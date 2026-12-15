# Problem 25 — Perfectoid dynamical towers

Lean proves the fixed-precision criterion for finite endomorphisms of nonzero strict affinoids over perfectoid fields with globally dense affinoid tilde-limits. It proves finite scalar invariance and reduces the bounded generic-field criterion to the classical distinguished-presentation theorem over the completed algebraic closure. The classical theorem and the general rigid-space comparison remain outside this proof.

[Precision.lean](Precision.lean) works on the original power-bounded ring. [Criterion.lean](Criterion.lean) proves the generic-field test using an iterate image after finite Galois base change. See [the affinoid proof](../../../notes/Problem25Affinoid.md).

[ArbitraryExtension.lean](ArbitraryExtension.lean) proves invariance of the affinoid limit criterion under any finite extension of the ground field. [FieldExtension.lean](FieldExtension.lean) proves perfectoidness of finite normed field extensions.

[InitialIdeal.lean](InitialIdeal.lean) and [RegularModel.lean](RegularModel.lean) prove sufficient polynomial tests for a distinguished presentation after any finite scalar extension.

[ClosureFinal.lean](ClosureFinal.lean) proves the geometric comparison. [ClosureQuotient.lean](ClosureQuotient.lean) reduces the bounded criterion to the classical quotient-norm theorem. See [the proof](../../../notes/Problem25Affinoid.md#a-comparison-over-the-completed-algebraic-closure).

See the [proof guide](../../../notes/SevenQuestions.md) for the hypotheses and the remaining steps.

[Challenge.lean](Challenge.lean) states the comparison proved in [Solution.lean](Solution.lean) by `ScottishBook.Question25.solution`.

## The affinoid test

[Generic.lean](Generic.lean) and [Degree.lean](Degree.lean) construct the fields of the minimal primes, the action and the bound on the iterate. [Affinoid.lean](Affinoid.lean) treats distinguished quotients. [Stationary.lean](Stationary.lean) constructs the completed analytic tower with no multiplicative norm assumption. [Necessary.lean](Necessary.lean) and [Paths.lean](Paths.lean) give the implications for arbitrary reduced strict affinoids. [The proof](../../../notes/Problem25Affinoid.md) distinguishes global and local density.

## Further proofs

- [TwentyFivePoint.lean](TwentyFivePoint.lean)
- [Permutation.lean](Permutation.lean)
- [TwentyFiveComponents.lean](TwentyFiveComponents.lean)
- [TwentyFiveSingular.lean](TwentyFiveSingular.lean)

Build with `lake build LocalPerfectoid.Questions.Q25.Solution` from the repository root.

[All forty questions](../README.md) · [Statement scope](../../../STATEMENTS.md)
