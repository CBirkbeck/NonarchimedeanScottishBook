# Problem 34 — Perfectoid completed fibres and a nonperfectoid total space

**Status:** new scoped counterexample.

Fibres are categorical adic pullbacks over the completed residue pair, retaining its higher-rank valuation data. Under this convention the example contradicts the book’s affinoid comment. The morphism is not finite.

## Challenge and solution

- [Challenge.lean](Challenge.lean) states the exact target as a proposition, without importing this question's final proof module.
- [Solution.lean](Solution.lean) imports the existing proofs and checks the target using the declarations below.

- `ScottishBook.Question34.solution`

The challenge may use shared definitions and supporting lemmas. It is an explicit target, not a separate Mathlib-only development or a Comparator certificate. The import-closure check verifies that the corresponding final proof module is absent from the challenge's dependencies.

## Proof code

- [AdicFibreResults.lean](../../Shared/AdicFibreResults.lean)
- [FiniteAdicFibres.lean](FiniteAdicFibres.lean)
- [Translation.lean](../../Shared/Translation.lean)
- [ReducedFibres.lean](ReducedFibres.lean)
- [Fibres.lean](../../Shared/Fibres.lean)
- [Obstruction.lean](../../Shared/Obstruction.lean)
- [Tower.lean](Tower.lean)

This folder contains 4 relocated question-specific proof modules. Reused dependencies remain in [Shared](../../Shared/README.md); they are not duplicated. The [layout manifest](../../../layout-manifest.json) records every old and new source path. Existing theorem names are unchanged.

From the repository root, build this question with:

```bash
lake build LocalPerfectoid.Questions.Q34.Solution
```

The main `bash verify.sh` command builds all main-project questions and runs the module-origin axiom audit.

[All forty questions](../README.md) · [Statement scope](../../../STATEMENTS.md) · [Original Problem 34](https://scripts.mit.edu/~kedlaya/wiki/index.php?title=The_Nonarchimedean_Scottish_Book#Problem_34)
