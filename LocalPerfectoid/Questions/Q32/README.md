# Problem 32 — Sheafiness after perfectoid scalar extension

**Status:** new affirmative answer.

[AnyRadius.lean](AnyRadius.lean) covers any Banach quotient of a finite polydisc over the perfectoid field, at arbitrary positive real radii. It allows nonreduced and singular coefficient algebras. The [proof guide](../../../notes/Problem32Radii.md) describes the weighted extension, strictification and descent. For [radii in the divisible hull](Polyradius.lean) the presentation may also be purely algebraic.

## Challenge and solution

- [Challenge.lean](Challenge.lean) states the exact target as a proposition, without importing this question's final proof module.
- [Solution.lean](Solution.lean) imports the existing proofs and checks the target using the declarations below.

- `ScottishBook.Question32.solution`
- `ScottishBook.Question32.anyRadius`

The challenge may use shared definitions and supporting lemmas. It is an explicit target, not a separate Mathlib-only development or a Comparator certificate. The import-closure check verifies that the corresponding final proof module is absent from the challenge's dependencies.

## Proof code

- [IndMain32.lean](IndMain32.lean)
- [AnyRadius.lean](AnyRadius.lean)
- [TensorRetraction.lean](TensorRetraction.lean)
- [Strict.lean](Strict.lean)
- [ScalarExtension.lean](ScalarExtension.lean)
- [Overfield.lean](Overfield.lean)
- [Polyradius.lean](Polyradius.lean)
- [SplitDescent.lean](SplitDescent.lean)
- [Weighted.lean](Weighted.lean)
- [Leading.lean](Leading.lean)
- [Monomials.lean](Monomials.lean)
- [ConstantTerm.lean](ConstantTerm.lean)
- [WeightedDescent.lean](WeightedDescent.lean)
- [AnalyticTranslationMixed.lean](AnalyticTranslationMixed.lean)
- [NilResults.lean](NilResults.lean)
- [Desc32Principal.lean](Desc32Principal.lean)
- [Quot32AllFinite.lean](Quot32AllFinite.lean)
- [Desc32Tor.lean](Desc32Tor.lean)
- [Desc32Oka.lean](Desc32Oka.lean)
- [Desc32Affinoid.lean](Desc32Affinoid.lean)
- [IndWeier32Original.lean](IndWeier32Original.lean)

This folder contains 69 relocated question-specific proof modules. Reused dependencies remain in [Shared](../../Shared/README.md); they are not duplicated. The [layout manifest](../../../layout-manifest.json) records every old and new source path. Existing theorem names are unchanged.

From the repository root, build this question with:

```bash
lake build LocalPerfectoid.Questions.Q32.Solution
```

The main `bash verify.sh` command builds all main-project questions and runs the module-origin axiom audit.

[All forty questions](../README.md) · [Statement scope](../../../STATEMENTS.md) · [Original Problem 32](https://scripts.mit.edu/~kedlaya/wiki/index.php?title=The_Nonarchimedean_Scottish_Book#Problem_32)
