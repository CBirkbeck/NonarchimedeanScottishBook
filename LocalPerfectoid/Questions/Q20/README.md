# Problem 20 — Seminormal integral extensions

The result holds in characteristic p and for absolutely integrally closed perfectoid Tate bases. Lean proves descent of the one-equation approximation through finite group actions, a quantitative cyclotomic Fourier approximation for every prime and integral trace bounds for Kummer extensions. General mixed-characteristic approximation and nonsplit descent remain.

See the [proof guide](../../../notes/SevenQuestions.md) for the hypotheses and the remaining steps.

## Mixed-characteristic ingredients

[FourierApprox.lean](FourierApprox.lean) constructs coefficientwise uniformly Cauchy arrays supported on finite groups of $p$-power roots of unity, with explicit Fourier decay and uniform decay for products of twisted conjugates. The [construction](../../../notes/Problem20Fourier.md) uses truncated cyclotomic products. The distance calculations, initial approximation, subsequent phases and finite Fourier inversion are proved in the six supporting Fourier modules.

[Kummer.lean](Kummer.lean) obtains compatible roots of a unit multiple of $p$ and Frobenius surjectivity modulo $p$ for an integral perfectoid ring. The normalized Kummer coordinates generate an integral extension retaining these properties. [KummerTrace.lean](KummerTrace.lean) constructs a linear retraction of the full monic algebra with an explicit bound on integral elements. Applying these estimates to the infinite tower and descending the radical approximation still require work.

## Challenge and solution

- [Challenge.lean](Challenge.lean) states the exact target as a proposition, without importing this question's final proof module.
- [Solution.lean](Solution.lean) imports the existing proofs and checks the target using the declarations below.

- `ScottishBook.Question20.solution`

The challenge may use shared definitions and supporting lemmas. It is an explicit target, not a separate Mathlib-only development or a Comparator certificate. The import-closure check verifies that the corresponding final proof module is absent from the challenge's dependencies.

## Proof code

- [TwentyImproved.lean](TwentyImproved.lean)
- [TwentyDescentCover.lean](TwentyDescentCover.lean)
- [FixedApproximation.lean](FixedApproximation.lean)
- [TwentyMain.lean](TwentyMain.lean)
- [TwentyCollision.lean](TwentyCollision.lean)

This folder contains 5 relocated question-specific proof modules. Reused dependencies remain in [Shared](../../Shared/README.md); they are not duplicated. The [layout manifest](../../../layout-manifest.json) records every old and new source path. Existing theorem names are unchanged.

From the repository root, build this question with:

```bash
lake build LocalPerfectoid.Questions.Q20.Solution
```

The main `bash verify.sh` command builds all main-project questions and runs the module-origin axiom audit.

[All forty questions](../README.md) · [Statement scope](../../../STATEMENTS.md) · [Original Problem 20](https://scripts.mit.edu/~kedlaya/wiki/index.php?title=The_Nonarchimedean_Scottish_Book#Problem_20)
