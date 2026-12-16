# Problem 36 — When an endomorphism is an automorphism

**Status:** new answers to the proposed tests.

For proper isometric field endomorphisms the distance from the parameter to the image has supremum equal to the parameter norm. Lean constructs a proper isometric endomorphism with a quantitative lower bound on the distance to the image. Density of proper parameters is unconditional. Continuous and abstract criteria, additive tests and finite minima are also proved.

Tame algebraicity is sufficient but unnecessary for continuous maps. Without continuity it is insufficient even for a map fixing the parameter; no parameter-image-only characterization can work.

The [continuous criterion](../../Shared/TameMain.lean) tests Taylor coefficients. The [abstract criterion](../../Shared/TameStatements.lean) tests algebraic generation. The [additive-polynomial criterion](Additive.lean) detects every strict positive upper bound on the distance from the parameter to the image. Lean [clears denominators](FiniteTests.lean), proves the [finite minimum limit](Minima.lean), and constructs [all continuous parameters](Substitution.lean). The [density theorems](Density.lean) include the dense Gδ assertion and meagreness on every parameter sphere. [Proper.lean](Proper.lean) constructs the necessary embedding and proves density of proper parameters without external hypotheses. [Distance.lean](Distance.lean) gives the sharp supremum, as in the [proof note](../../../notes/Problem36Parameters.md).

## Challenge and solution

- [Challenge.lean](Challenge.lean) states the exact target as a proposition, without importing this question's final proof module.
- [Solution.lean](Solution.lean) imports the existing proofs and checks the target using the declarations below.

- `ScottishBook.Question36.solution`

The challenge may use shared definitions and supporting lemmas. It is an explicit target, not a separate Mathlib-only development or a Comparator certificate. The import-closure check verifies that the corresponding final proof module is absent from the challenge's dependencies.

## Proof code

- [Additive.lean](Additive.lean)
- [TameStatements.lean](../../Shared/TameStatements.lean)

The core proof code for this question is shared with other questions and remains in Shared. Reused dependencies remain in [Shared](../../Shared/README.md); they are not duplicated. The [layout manifest](../../../layout-manifest.json) records every old and new source path. Existing theorem names are unchanged.

From the repository root, build this question with:

```bash
lake build LocalPerfectoid.Questions.Q36.Solution
```

The main `bash verify.sh` command builds all main-project questions and runs the module-origin axiom audit.

[All forty questions](../README.md) · [Statement scope](../../../STATEMENTS.md) · [Original Problem 36](https://scripts.mit.edu/~kedlaya/wiki/index.php?title=The_Nonarchimedean_Scottish_Book#Problem_36)
