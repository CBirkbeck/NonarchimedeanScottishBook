# Problem 2 — Uniform perfectoid rational covers

**Status:** new scoped counterexamples.

This independent target is the uniform equal-characteristic rational-cover statement. The solution also imports the mixed-characteristic and geometric variants. The presentation is nonsheafy; the sheafification interpretation is in SCOPE.md.

The [gap theorem](../../../notes/Problem2Gap.md) gives a sufficient bound on Čech lifting constants and proves that any sheafy counterexample must violate it. Over a Tate $\mathbf Q_p$-algebra, descent is equivalent to closedness of the first Čech difference image on the tilted cover. For general Tate rings the same test works after a prime-to-$p$ root extension. These are mathematical arguments for review. The unrestricted mixed-characteristic sheafy case remains open here.

## Challenge and solution

- [Challenge.lean](Challenge.lean) states the exact target as a proposition, without importing this question's final proof module.
- [Solution.lean](Solution.lean) imports the existing proofs and checks the target using the declarations below.

- `ScottishBook.Question02.solution`

The challenge may use shared definitions and supporting lemmas. It is an explicit target, not a separate Mathlib-only development or a Comparator certificate. The import-closure check verifies that the corresponding final proof module is absent from the challenge's dependencies.

## Proof code

- [Solution.lean](../../Shared/Solution.lean)
- [ScottishBook.lean](../../Shared/ScottishBook.lean)
- [StableDescent.lean](../../Shared/StableDescent.lean)
- [MixedResults.lean](../../Shared/MixedResults.lean)
- [MixedGluing.lean](MixedGluing.lean)
- [MixedSpace.lean](../../Shared/MixedSpace.lean)

This folder contains 1 relocated question-specific proof module. Reused dependencies remain in [Shared](../../Shared/README.md); they are not duplicated. The [layout manifest](../../../layout-manifest.json) records every old and new source path. Existing theorem names are unchanged.

From the repository root, build this question with:

```bash
lake build LocalPerfectoid.Questions.Q02.Solution
```

The main `bash verify.sh` command builds all main-project questions and runs the module-origin axiom audit.

[All forty questions](../README.md) · [Statement scope](../../../STATEMENTS.md) · [Original Problem 2](https://scripts.mit.edu/~kedlaya/wiki/index.php?title=The_Nonarchimedean_Scottish_Book#Problem_2)
