# Problem 25 — Perfectoid dynamical towers

Lean proves a finite coordinate test on strict affinoids for globally dense affinoid tilde-limits. Over a perfectoid field of characteristic p the bounded reduction criterion holds for every nonzero strict affinoid and every finite endomorphism. In mixed characteristic it follows from stability of the Gauss fraction fields. The proof includes the integral presentation, simultaneous polynomial correction equations and contractive left inverses. Field stability and the general rigid-space comparison remain open in Lean.

For every nonzero strict affinoid over a perfectoid field of characteristic $p$ and every finite endomorphism, the bounded generic-field test on the canonical reduction is equivalent to existence of a globally dense perfectoid affinoid tilde-limit. In mixed characteristic [GaussRank.lean](GaussRank.lean) reduces the same equivalence to stability for Gauss fraction fields over the completed algebraic closure. The [polynomial coefficient equations](SolvePoly.lean) used in the stability argument have solutions in all characteristics. See [EqualChar.lean](EqualChar.lean) and the [proof](../../../notes/Problem25Affinoid.md#equal-characteristic-via-power-coordinates).

An invariant presentation with initial ideal $J$ computes the generic-field test on the polynomial quotient by $\sqrt J$. A positive power preserves the test as well as existence of a globally dense perfectoid affinoid tilde-limit. See [FormalFinal.lean](FormalFinal.lean) and the [proof](../../../notes/Problem25Affinoid.md#computing-the-field-test-on-the-polynomial-model).

The bounded test also works with a nonradical initial ideal if some iterate of a lift kills the nilpotent special-fibre directions. The proof gives a stopping rule for this condition. See [FormalExtension.lean](FormalExtension.lean) and the [proof](../../../notes/Problem25Affinoid.md#the-bounded-test-from-a-nonreduced-model).

[DigitTest.lean](DigitTest.lean) tests a single iterate on the coordinate images of any strict presentation by finitely many equations with power-bounded unknowns. The depth can be chosen before the endomorphism. The theorem does not bound the iterate.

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
