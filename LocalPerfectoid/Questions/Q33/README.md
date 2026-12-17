# Problem 33 — Sheafiness of Witt vectors

Sheafiness descends to a complete adic ring from a sheafy Tate ring admitting a module retraction with a bounded shift in the defining filtrations. The proof allows extra numerators and higher-rank valuations. The Witt ring in Problem 33 is complete and separated in its specified topology. The construction of the auxiliary perfectoid ring is in progress.

[Challenge.lean](Challenge.lean) and [Solution.lean](Solution.lean) record the general descent theorem and the Witt completeness theorem. [The mathematical proof](../../../notes/Problem33.md) explains how they apply to the book.

## Proof code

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
