# Problem 18 — The trace test on a completed tower

The canonical spectral completion and the trace equivalence are checked for towers of affinoids with finite injective transitions and power-multiplicative norms. The frame tower of an arbitrary local system remains.

See the [proof guide](../../../notes/SevenQuestions.md) for the hypotheses and the remaining steps.

## Challenge and solution

- [Challenge.lean](Challenge.lean) states the exact target as a proposition, without importing this question's final proof module.
- [Solution.lean](Solution.lean) imports the existing proofs and checks the target using the declarations below.

- `ScottishBook.Question18.solution`

The challenge may use shared definitions and supporting lemmas. It is an explicit target, not a separate Mathlib-only development or a Comparator certificate. The import-closure check verifies that the corresponding final proof module is absent from the challenge's dependencies.

## Proof code

- [Affinoid.lean](Affinoid.lean)
- [Completion.lean](Completion.lean)
- [EighteenTower.lean](EighteenTower.lean)
- [EighteenMain.lean](EighteenMain.lean)
- [EighteenEtale.lean](EighteenEtale.lean)

This folder contains 9 relocated question-specific proof modules. Reused dependencies remain in [Shared](../../Shared/README.md); they are not duplicated. The [layout manifest](../../../layout-manifest.json) records every old and new source path. Existing theorem names are unchanged.

From the repository root, build this question with:

```bash
lake build LocalPerfectoid.Questions.Q18.Solution
```

The main `bash verify.sh` command builds all main-project questions and runs the module-origin axiom audit.

[All forty questions](../README.md) · [Statement scope](../../../STATEMENTS.md) · [Original Problem 18](https://scripts.mit.edu/~kedlaya/wiki/index.php?title=The_Nonarchimedean_Scottish_Book#Problem_18)
