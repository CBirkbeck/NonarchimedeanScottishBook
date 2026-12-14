# Problem 32 — Sheafiness after perfectoid scalar extension

**Status:** new affirmative answer.

The coefficient algebra is any strict Tate affinoid algebra over the perfectoid field, including singular and nonreduced algebras. The [proof for arbitrary real polyradii](../../../notes/Problem32Radii.md) reduces the general case to the strict theorem. Lean handles [radii in the divisible hull of the value group](Polyradius.lean) and proves a [descent theorem](SplitDescent.lean) from a continuous linear splitting on the original rings. For [ordered monomial expansions](WeightedDescent.lean), Lean derives the power-multiplicative norm, perfectoidness and the continuous splitting. Constructing these series rings and the strict tensor presentation for general radii remains in prose.

## Challenge and solution

- [Challenge.lean](Challenge.lean) states the exact target as a proposition, without importing this question's final proof module.
- [Solution.lean](Solution.lean) imports the existing proofs and checks the target using the declarations below.

- `ScottishBook.Question32.solution`

The challenge may use shared definitions and supporting lemmas. It is an explicit target, not a separate Mathlib-only development or a Comparator certificate. The import-closure check verifies that the corresponding final proof module is absent from the challenge's dependencies.

## Proof code

- [IndMain32.lean](IndMain32.lean)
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
