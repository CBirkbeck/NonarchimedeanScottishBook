# Problem 15 — Coherence of Witt vectors

The Witt ring of a perfect valuation domain of characteristic p with full real value group is coherent if the metric completion of the fraction field is spherically complete. The field itself need not be complete. The lifting theorem applies to any commutative ring complete and separated along a regular element with such a valuation quotient.

[Challenge.lean](Challenge.lean) states the positive direction independently.
[Solution.lean](Solution.lean) proves it as `ScottishBook.Question15.solution`
using `LocalPerfectoid.ScottishBook.problem15`. The [proof and sources](../../../notes/Problem15.md)
explain the necessity results from the literature.

## Proof code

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

Build with `lake build LocalPerfectoid.Questions.Q15.Solution`.

[All forty questions](../README.md) · [Statement scope](../../../STATEMENTS.md) · [Original Problem 15](https://scripts.mit.edu/~kedlaya/wiki/index.php?title=The_Nonarchimedean_Scottish_Book#Problem_15)
