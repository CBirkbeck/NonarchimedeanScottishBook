# Problem 20 — Seminormal integral extensions

The result holds in characteristic p and for absolutely integrally closed perfectoid Tate bases. The one-equation approximation descends through finite group actions under Frobenius surjectivity modulo p. The general nonsplit case remains.

See the [proof guide](../../../notes/SevenQuestions.md) for the hypotheses and the remaining steps.

## Challenge and solution

- [Challenge.lean](Challenge.lean) states the exact target as a proposition, without importing this question's final proof module.
- [Solution.lean](Solution.lean) imports the existing proofs and checks the target using the declarations below.

- `ScottishBook.Question20.solution`

The challenge may use shared definitions and supporting lemmas. It is an explicit target, not a separate Mathlib-only development or a Comparator certificate. The import-closure check verifies that the corresponding final proof module is absent from the challenge's dependencies.

## Proof code

- [TwentyImproved.lean](TwentyImproved.lean)
- [TwentyDescentCover.lean](TwentyDescentCover.lean)
- [FixedApproximation.lean](FixedApproximation.lean)
- [TwentyMain.lean](TwentyMain.lean)
- [TwentyCollision.lean](TwentyCollision.lean)

This folder contains 5 relocated question-specific proof modules. Reused dependencies remain in [Shared](../../Shared/README.md); they are not duplicated. The [layout manifest](../../../layout-manifest.json) records every old and new source path. Existing theorem names are unchanged.

From the repository root, build this question with:

```bash
lake build LocalPerfectoid.Questions.Q20.Solution
```

The main `bash verify.sh` command builds all main-project questions and runs the module-origin axiom audit.

[All forty questions](../README.md) · [Statement scope](../../../STATEMENTS.md) · [Original Problem 20](https://scripts.mit.edu/~kedlaya/wiki/index.php?title=The_Nonarchimedean_Scottish_Book#Problem_20)
