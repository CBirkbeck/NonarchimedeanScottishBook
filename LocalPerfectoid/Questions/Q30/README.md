# Problem 30 — A derivation obstruction on the analytic stalk

[Ordinary.lean](Ordinary.lean) constructs the complete Tate domain from hypotheses on the ordinary coefficient ring and its inner evaluations. The zeroth coefficient gives an injective evaluation. Lean proves the associated stalk is nonnoetherian and the global ring is nonuniform in positive characteristic. Verifying the ordinary annulus input data and strong noetherianity of the constructed ring remains.

See the [proof guide](../../../notes/SevenQuestions.md) for the hypotheses and the remaining steps.

The [proposed example](../../../notes/Problem30Stalk.md) includes a separate mathematical computation of the stalk.

## Challenge and solution

- [Challenge.lean](Challenge.lean) states the exact target as a proposition, without importing this question's final proof module.
- [Solution.lean](Solution.lean) imports the existing proofs and checks the target using the declarations below.

- `ScottishBook.Question30.solution`

The challenge may use shared definitions and supporting lemmas. It is an explicit target, not a separate Mathlib-only development or a Comparator certificate. The import-closure check verifies that the corresponding final proof module is absent from the challenge's dependencies.

## Proof code

- [ThirtyConstruction.lean](ThirtyConstruction.lean)
- [Rational.lean](Rational.lean)
- [Dense.lean](Dense.lean)
- [Graph.lean](Graph.lean)
- [GraphRing.lean](GraphRing.lean)
- [GraphStalk.lean](GraphStalk.lean)
- [Ordinary.lean](Ordinary.lean)
- [ThirtyNextChart.lean](ThirtyNextChart.lean)
- [ThirtyNextDifference.lean](ThirtyNextDifference.lean)
- [ThirtyDual.lean](ThirtyDual.lean)

This folder contains 3 relocated question-specific proof modules. Reused dependencies remain in [Shared](../../Shared/README.md); they are not duplicated. The [layout manifest](../../../layout-manifest.json) records every old and new source path. Existing theorem names are unchanged.

From the repository root, build this question with:

```bash
lake build LocalPerfectoid.Questions.Q30.Solution
```

The main `bash verify.sh` command builds all main-project questions and runs the module-origin axiom audit.

[All forty questions](../README.md) · [Statement scope](../../../STATEMENTS.md) · [Original Problem 30](https://scripts.mit.edu/~kedlaya/wiki/index.php?title=The_Nonarchimedean_Scottish_Book#Problem_30)
