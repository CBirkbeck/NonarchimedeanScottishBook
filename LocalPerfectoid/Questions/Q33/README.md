# Problem 33 — Sheafiness of Witt vectors

**Status:** the question as posed was answered by [Liu (2024), Theorem 1.1](https://arxiv.org/abs/2411.03573), who also proves that the structure sheaf is acyclic. This folder formalizes sheafiness by a separate proof and extends it from $R^+$ to every perfect ring of characteristic $p$ complete and separated for one principal ideal.

For a perfect ring S of characteristic p complete and separated for the ideal (x), the Witt ring W(S) with the (p,[x])-adic topology is sheafy. This includes every plus ring of a characteristic-p perfectoid Huber pair and every topologically nilpotent x. The conclusion holds on the full adic spectrum, including the nonanalytic locus.

[Challenge.lean](Challenge.lean) and [Solution.lean](Solution.lean) include the full Huber-ring assertion as `ScottishBook.Question33.sheafiness` and the principal-ideal version as `ScottishBook.Question33.general`. The proofs conclude in [WittSheaf.lean](WittSheaf.lean). [The mathematical proof](../../../notes/Problem33.md) also explains the descent and the choice of topology.

## Proof code

- [WittSheaf.lean](WittSheaf.lean)
- [Weighted.lean](Weighted.lean)
- [RootWitt.lean](RootWitt.lean)
- [RootApprox.lean](RootApprox.lean)
- [RootPower.lean](RootPower.lean)
- [RootDiagonal.lean](RootDiagonal.lean)
- [RootDigits.lean](RootDigits.lean)
- [RootNorm.lean](RootNorm.lean)
- [RootGauss.lean](RootGauss.lean)
- [RootMul.lean](RootMul.lean)
- [RootBasis.lean](RootBasis.lean)
- [RootIndex.lean](RootIndex.lean)
- [RootsCoeff.lean](RootsCoeff.lean)
- [Roots.lean](Roots.lean)
- [Mixed.lean](Mixed.lean)
- [WittPrime.lean](WittPrime.lean)
- [WittSlots.lean](WittSlots.lean)
- [WittWeight.lean](WittWeight.lean)
- [Weight.lean](Weight.lean)
- [Bridge.lean](Bridge.lean)
- [Pair.lean](Pair.lean)
- [Tate.lean](Tate.lean)
- [Variable.lean](Variable.lean)
- [Laurent.lean](Laurent.lean)
- [Approx.lean](Approx.lean)
- [Power.lean](Power.lean)
- [Projection.lean](Projection.lean)
- [WittSheafy.lean](WittSheafy.lean)
- [WittTopology.lean](WittTopology.lean)
- [Descent.lean](Descent.lean)
- [Natural.lean](Natural.lean)
- [Local.lean](Local.lean)
- [Mapping.lean](Mapping.lean)
- [Coords.lean](Coords.lean)
- [Lift.lean](Lift.lean)
- [Chart.lean](Chart.lean)
- [Cover.lean](Cover.lean)
- [Cut.lean](Cut.lean)
- [Filtration.lean](Filtration.lean)
- [Sheaf.lean](Sheaf.lean)
- [Glue.lean](Glue.lean)
- [Retract.lean](Retract.lean)
- [Complete.lean](Complete.lean)

Build with `lake build LocalPerfectoid.Questions.Q33.Solution`.

[All forty questions](../README.md) · [Statement scope](../../../STATEMENTS.md) · [Original Problem 33](https://scripts.mit.edu/~kedlaya/wiki/index.php?title=The_Nonarchimedean_Scottish_Book#Problem_33)
