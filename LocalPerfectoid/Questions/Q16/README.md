# Problem 16 — Compact supports and quotient criteria

The topological obstruction is unconditional. The two universal properties are proved for effective gluings with a locally compact equalizer test and the specified models. Instantiation for diamonds remains.

See the [proof guide](../../../notes/SevenQuestions.md) for the hypotheses and the remaining steps.

## Challenge and solution

- [Challenge.lean](Challenge.lean) states the exact target as a proposition, without importing this question's final proof module.
- [Solution.lean](Solution.lean) imports the existing proofs and checks the target using the declarations below.

- `ScottishBook.Question16.solution`

The challenge may use shared definitions and supporting lemmas. It is an explicit target, not a separate Mathlib-only development or a Comparator certificate. The import-closure check verifies that the corresponding final proof module is absent from the challenge's dependencies.

## Proof code

- [Quotient.lean](Quotient.lean)
- [SixteenAdvance.lean](SixteenAdvance.lean)
- [SixteenNextDescent.lean](SixteenNextDescent.lean)
- [SixteenMain.lean](SixteenMain.lean)

This folder contains 4 relocated question-specific proof modules. Reused dependencies remain in [Shared](../../Shared/README.md); they are not duplicated. The [layout manifest](../../../layout-manifest.json) records every old and new source path. Existing theorem names are unchanged.

From the repository root, build this question with:

```bash
lake build LocalPerfectoid.Questions.Q16.Solution
```

The main `bash verify.sh` command builds all main-project questions and runs the module-origin axiom audit.

[All forty questions](../README.md) · [Statement scope](../../../STATEMENTS.md) · [Original Problem 16](https://scripts.mit.edu/~kedlaya/wiki/index.php?title=The_Nonarchimedean_Scottish_Book#Problem_16)
