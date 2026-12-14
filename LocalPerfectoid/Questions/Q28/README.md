# Problem 28 — A strict multiplier vanishing on a rational open

**Status:** new example.

For every prime there is a perfectoid Tate domain and a strict multiplier with closed image which vanishes on a nonempty rational open. The target also records nonflatness. Mixed-characteristic examples are imported by Solution.

## Challenge and solution

- [Challenge.lean](Challenge.lean) states the exact target as a proposition, without importing this question's final proof module.
- [Solution.lean](Solution.lean) imports the existing proofs and checks the target using the declarations below.

- `ScottishBook.Question28.solution`

The challenge may use shared definitions and supporting lemmas. It is an explicit target, not a separate Mathlib-only development or a Comparator certificate. The import-closure check verifies that the corresponding final proof module is absent from the challenge's dependencies.

## Proof code

- [Problem28.lean](../../Shared/Problem28.lean)
- [MixedSpace.lean](../../Shared/MixedSpace.lean)

The core proof code for this question is shared with other questions and remains in Shared. Reused dependencies remain in [Shared](../../Shared/README.md); they are not duplicated. The [layout manifest](../../../layout-manifest.json) records every old and new source path. Existing theorem names are unchanged.

From the repository root, build this question with:

```bash
lake build LocalPerfectoid.Questions.Q28.Solution
```

The main `bash verify.sh` command builds all main-project questions and runs the module-origin axiom audit.

[All forty questions](../README.md) · [Statement scope](../../../STATEMENTS.md) · [Original Problem 28](https://scripts.mit.edu/~kedlaya/wiki/index.php?title=The_Nonarchimedean_Scottish_Book#Problem_28)
