# Problem 9 — Finite étale extension and stable uniformity

**Status:** new counterexample.

The general Huber-pair question has a negative answer. The Lean example is non-Tate and nonanalytic. The [analytic proof for review](../../../notes/Problem9Tate.md) gives a positive result for Tate rings and more generally for analytic Huber rings. It includes incomplete presentations by comparing completed rational rings. The [descent theorem](Descent.lean) is checked for faithfully flat finite étale maps of Tate Huber pairs. The underlying module argument works for every faithfully flat projective algebra with the module topology. Lean proves ascent for split covers and for covers split by an independently stably uniform, faithfully flat finite étale algebra. [PerfectAscent.lean](PerfectAscent.lean) proves ascent for every finite étale cover over a complete Hausdorff perfect Tate ring in characteristic $p$. [PerfectRetract.lean](PerfectRetract.lean) allows any Tate base admitting a continuous module retraction from such a ring. General Tate ascent still requires proof in Lean.

## Challenge and solution

- [Challenge.lean](Challenge.lean) states the exact target as a proposition, without importing this question's final proof module.
- [Solution.lean](Solution.lean) imports the existing proofs and checks the target using the declarations below.

- `ScottishBook.Question09.solution`

The challenge may use shared definitions and supporting lemmas. It is an explicit target, not a separate Mathlib-only development or a Comparator certificate. The import-closure check verifies that the corresponding final proof module is absent from the challenge's dependencies.

## Proof code

- [NineMain.lean](NineMain.lean)
- [Descent.lean](Descent.lean)
- [SplitAscent.lean](SplitAscent.lean)
- [SplittingCover.lean](SplittingCover.lean)
- [PerfectAscent.lean](PerfectAscent.lean)
- [PerfectRetract.lean](PerfectRetract.lean)

This folder contains 13 relocated question-specific proof modules. Reused dependencies remain in [Shared](../../Shared/README.md); they are not duplicated. The [layout manifest](../../../layout-manifest.json) records every old and new source path. Existing theorem names are unchanged.

From the repository root, build this question with:

```bash
lake build LocalPerfectoid.Questions.Q09.Solution
```

The main `bash verify.sh` command builds all main-project questions and runs the module-origin axiom audit.

[All forty questions](../README.md) · [Statement scope](../../../STATEMENTS.md) · [Original Problem 9](https://scripts.mit.edu/~kedlaya/wiki/index.php?title=The_Nonarchimedean_Scottish_Book#Problem_9)
