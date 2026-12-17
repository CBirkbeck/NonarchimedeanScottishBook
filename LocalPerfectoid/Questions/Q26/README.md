# Problem 26 — Acyclicity without affinoidness

**Status:** new counterexample, using higher-rank points.

The space is a quasicompact open in $\mathrm{Spa}(K,K^+)$ for a complete algebraically closed field $K$ of characteristic two. Its functions on every nonempty open are the constants $K$ and it has a single rank-one point. With $K^\circ$ in place of $K^+$ only that point remains, and it is affinoid. An example with $A^+=A^\circ$ on affinoid charts, where rank-one points control the geometry as in Liu’s rigid spaces, is not given here.

A quasicompact nonaffinoid perfectoid space has acyclic locally finitely presented analytic modules. The core proof gives the stronger flasqueness result for every quasi-coherent analytic module.

## Challenge and solution

- [Challenge.lean](Challenge.lean) states the exact target as a proposition, without importing this question's final proof module.
- [Solution.lean](Solution.lean) imports the existing proofs and checks the target using the declarations below.

- `ScottishBook.Question26.solution`

The challenge may use shared definitions and supporting lemmas. It is an explicit target, not a separate Mathlib-only development or a Comparator certificate. The import-closure check verifies that the corresponding final proof module is absent from the challenge's dependencies.

## Proof code

- [TwentySixMain.lean](TwentySixMain.lean)

This folder contains 14 relocated question-specific proof modules. Reused dependencies remain in [Shared](../../Shared/README.md); they are not duplicated. The [layout manifest](../../../layout-manifest.json) records every old and new source path. Existing theorem names are unchanged.

From the repository root, build this question with:

```bash
lake build LocalPerfectoid.Questions.Q26.Solution
```

The main `bash verify.sh` command builds all main-project questions and runs the module-origin axiom audit.

[All forty questions](../README.md) · [Statement scope](../../../STATEMENTS.md) · [Original Problem 26](https://scripts.mit.edu/~kedlaya/wiki/index.php?title=The_Nonarchimedean_Scottish_Book#Problem_26)
