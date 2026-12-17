# Problem 37 — Excellence of a one-variable Tate algebra

The [strongly noetherian example](../Q37/NonreducedCut.lean) answers the follow-up to Problem 7. In characteristic two a uniform sheafy Tate domain with a noetherian ring of definition acquires a nonzero square-zero element on a rational chart. See [the argument](../../../notes/NoetherianVariants.md). The proof uses the coefficient derivations of Problem 37 and runs in the main Lean project. The base in this example fails excellence, so this construction does not decide Problem 37 with a noetherian ring of definition.

**Status:** new counterexample.

An excellent complete strongly noetherian Tate ring can have a nonexcellent one-variable Tate algebra. The field topology in the example is nonuniform; a noetherian ring of definition is not supplied.

The [additional arguments](../../../notes/NoetherianVariants.md) are for review. For an excellent base admitting a noetherian ring of definition, they give universal catenarity of the restricted algebra. Quasi-excellence still needs proof. In prime characteristic, finite Frobenius gives excellence for strongly noetherian bases even without a noetherian ring of definition.

## Challenge and solution

- [Challenge.lean](Challenge.lean) states the exact target as a proposition, without importing this question's final proof module.
- [Solution.lean](Solution.lean) imports the existing proofs and checks the target using the declarations below.

- `ScottishBook.Question37.solution`

The challenge may use shared definitions and supporting lemmas. It is an explicit target, not a separate Mathlib-only development or a Comparator certificate. The import-closure check verifies that the corresponding final proof module is absent from the challenge's dependencies.

## Proof code

- [ThirtySeven.lean](ThirtySeven.lean)

This folder contains 16 relocated question-specific proof modules. Reused dependencies remain in [Shared](../../Shared/README.md); they are not duplicated. The [layout manifest](../../../layout-manifest.json) records every old and new source path. Existing theorem names are unchanged.

From the repository root, build this question with:

```bash
lake build LocalPerfectoid.Questions.Q37.Solution
```

The main `bash verify.sh` command builds all main-project questions and runs the module-origin axiom audit.

[All forty questions](../README.md) · [Statement scope](../../../STATEMENTS.md) · [Original Problem 37](https://scripts.mit.edu/~kedlaya/wiki/index.php?title=The_Nonarchimedean_Scottish_Book#Problem_37)
