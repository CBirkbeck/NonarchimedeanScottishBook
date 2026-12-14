# Problem 21 — Residue fields in a finite étale tower

The ring implication fails for finite étale towers at every prime. No perfectoid open atlas exists on the presentation. At one point, the associated sheaf of rings has no perfectoid ring of sections on any open neighbourhood, at any prime. Sheafiness of the particular completed tower remains to be proved.

See the [proof guide](../../../notes/SevenQuestions.md) for the hypotheses and the remaining steps.

## Challenge and solution

- [Challenge.lean](Challenge.lean) states the exact target as a proposition, without importing this question's final proof module.
- [Solution.lean](Solution.lean) imports the existing proofs and checks the target using the declarations below.

- `ScottishBook.Question21.counterexample`
- `ScottishBook.Question21.rootCriterion`

The challenge may use shared definitions and supporting lemmas. It is an explicit target, not a separate Mathlib-only development or a Comparator certificate. The import-closure check verifies that the corresponding final proof module is absent from the challenge's dependencies.

## Proof code

- [TwentyOneMain.lean](TwentyOneMain.lean) proves the strengthened [tower statement](TwentyOneQuestion.lean).
- [Stalk.lean](Stalk.lean)
- [Sheafification.lean](Sheafification.lean)
- [TwentyOneAtlas.lean](TwentyOneAtlas.lean)
- [ResidueCriterion.lean](ResidueCriterion.lean)
- [FibreStableResults.lean](../../Shared/FibreStableResults.lean)

This folder contains 1 relocated question-specific proof module. Reused dependencies remain in [Shared](../../Shared/README.md); they are not duplicated. The [layout manifest](../../../layout-manifest.json) records every old and new source path. Existing theorem names are unchanged.

From the repository root, build this question with:

```bash
lake build LocalPerfectoid.Questions.Q21.Solution
```

The main `bash verify.sh` command builds all main-project questions and runs the module-origin axiom audit.

[All forty questions](../README.md) · [Statement scope](../../../STATEMENTS.md) · [Original Problem 21](https://scripts.mit.edu/~kedlaya/wiki/index.php?title=The_Nonarchimedean_Scottish_Book#Problem_21)
