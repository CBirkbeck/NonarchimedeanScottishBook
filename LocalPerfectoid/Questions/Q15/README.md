# Problem 15 — Coherence of Witt vectors

For any perfect nonfield valuation domain of characteristic p the Witt ring is coherent exactly when the valuation is given by a real norm with all positive real values and the metric completion of the fraction field is spherically complete. This includes incomplete valuation fields. Higher rank and every proper real value subgroup give noncoherence. For each prime there are explicit countable negative examples and incomplete positive examples.

[Challenge.lean](Challenge.lean) states the positive direction and the
general classification independently. [Solution.lean](Solution.lean)
proves `ScottishBook.Question15.classification` using
`LocalPerfectoid.ScottishBook.problem15_classification`.
The theorem `ScottishBook.Question15.examples` gives witnesses of both behaviours for every prime. [The proof and sources](../../../notes/Problem15.md) give both directions.

## Proof code

- [Examples.lean](Examples.lean)
- [Classification.lean](Classification.lean)
- [Positive.lean](Positive.lean)
- [Chains.lean](Chains.lean)
- [BoundedIdeals.lean](BoundedIdeals.lean)
- [ChainsInduction.lean](ChainsInduction.lean)
- [IntegerIdeals.lean](IntegerIdeals.lean)
- [IntegerComplete.lean](IntegerComplete.lean)
- [IntegerValue.lean](IntegerValue.lean)
- [Reduce.lean](Reduce.lean)
- [Pivot.lean](Pivot.lean)
- [Surject.lean](Surject.lean)
- [Closed.lean](Closed.lean)
- [Kernel.lean](Kernel.lean)
- [Coherent.lean](Coherent.lean)
- [Witt.lean](Witt.lean)
- [Obstruction.lean](Obstruction.lean)
- [Regular.lean](Regular.lean)
- [Adic.lean](Adic.lean)
- [Digits.lean](Digits.lean)
- [Product.lean](Product.lean)
- [Residue.lean](Residue.lean)
- [Colon.lean](Colon.lean)
- [ContradictionDigit.lean](ContradictionDigit.lean)
- [Impossible.lean](Impossible.lean)
- [Series.lean](Series.lean)
- [Negative.lean](Negative.lean)
- [EmptyBalls.lean](EmptyBalls.lean)
- [LimitProducts.lean](LimitProducts.lean)
- [ResidueBalls.lean](ResidueBalls.lean)
- [GeometricObstruction.lean](GeometricObstruction.lean)
- [RealCriterion.lean](RealCriterion.lean)
- [Tail.lean](Tail.lean)
- [Higher.lean](Higher.lean)
- [RealField.lean](RealField.lean)
- [Gauss.lean](Gauss.lean)
- [CommonMultiples.lean](CommonMultiples.lean)
- [FullValue.lean](FullValue.lean)
- [Incomplete.lean](Incomplete.lean)
- [DenseTransfer.lean](DenseTransfer.lean)
- [SmallCounterexample.lean](SmallCounterexample.lean)
- [HahnGap.lean](HahnGap.lean)
- [HahnRoot.lean](HahnRoot.lean)
- [HahnDense.lean](HahnDense.lean)
- [HahnExample.lean](HahnExample.lean)
- [HahnPerfect.lean](HahnPerfect.lean)
- [HahnApprox.lean](HahnApprox.lean)
- [HahnBall.lean](HahnBall.lean)

Build with `lake build LocalPerfectoid.Questions.Q15.Solution`.

[All forty questions](../README.md) · [Statement scope](../../../STATEMENTS.md) · [Original Problem 15](https://scripts.mit.edu/~kedlaya/wiki/index.php?title=The_Nonarchimedean_Scottish_Book#Problem_15)
