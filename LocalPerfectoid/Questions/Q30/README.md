# Problem 30 — A nonnoetherian stalk on a complete noetherian Tate domain

[`ScottishThirty.Annulus.example_at_prime`](Example.lean) constructs the graph over the two-endpoint Laurent completion for every prime, including two. It proves completeness, the Tate property, the domain property, characteristic $p$, nonuniformity and the failure of noetherianity of the rational-section stalk. [Point.lean](Point.lean) proves support zero and transfers the obstruction to the ordinary associated sheaf. The explicit evaluation uses the irrational outer Gauss field.

The [proposed solution](../../../notes/Problem30Stalk.md) requires strong noetherianity of this same ring. Lean proves the [uniform correction estimates](Correction.lean), [closed multiplication](Principal.lean) and [isometric gluing](Local.lean). [Difference.lean](Difference.lean) proves strict exactness of the constrained rings at every rational cut with no extra Tate variables. [PieceNoeth.lean](PieceNoeth.lean) proves strong noetherianity on rational intervals crossing no threshold.

[`Annulus.noetherian_example`](Noetherian.lean) proves ordinary noetherianity of the same domain. For each principal generator, [Locus.lean](Locus.lean) detects the finitely many radii where its scalar component can fail to be a unit. [Subdivision.lean](Subdivision.lean) avoids these radii, so [Separate.lean](Separate.lean) splits the principal quotient at each cut. Positive numbers of Tate variables still require the Weierstrass and patching steps. The [proof guide](../../../notes/SevenQuestions.md) distinguishes these steps.

## Challenge and solution

- [Challenge.lean](Challenge.lean) states the exact target as a proposition, without importing this question's final proof module.
- [Solution.lean](Solution.lean) imports the existing proofs and checks the target using the declarations below.

- `ScottishBook.Question30.solution`

The challenge may use shared definitions and supporting lemmas. It is an explicit target, not a separate Mathlib-only development or a Comparator certificate. The import-closure check verifies that the corresponding final proof module is absent from the challenge's dependencies.

## Proof code

- [ThirtyConstruction.lean](ThirtyConstruction.lean)
- [Rational.lean](Rational.lean)
- [Dense.lean](Dense.lean)
- [Graph.lean](Graph.lean)
- [GraphRing.lean](GraphRing.lean)
- [GraphStalk.lean](GraphStalk.lean)
- [Ordinary.lean](Ordinary.lean)
- [Radii.lean](Radii.lean)
- [Annulus.lean](Annulus.lean)
- [Restriction.lean](Restriction.lean)
- [GaussField.lean](GaussField.lean)
- [Derivative.lean](Derivative.lean)
- [Correction.lean](Correction.lean)
- [Symbols.lean](Symbols.lean)
- [Principal.lean](Principal.lean)
- [Example.lean](Example.lean)
- [Point.lean](Point.lean)
- [Cut.lean](Cut.lean)
- [Glue.lean](Glue.lean)
- [Expansion.lean](Expansion.lean)
- [Local.lean](Local.lean)
- [Density.lean](Density.lean)
- [Lifts.lean](Lifts.lean)
- [Scalar.lean](Scalar.lean)
- [Overlap.lean](Overlap.lean)
- [Difference.lean](Difference.lean)
- [Generators.lean](Generators.lean)
- [OrdNoeth.lean](OrdNoeth.lean)
- [PieceNoeth.lean](PieceNoeth.lean)
- [Locus.lean](Locus.lean)
- [Separate.lean](Separate.lean)
- [Subdivision.lean](Subdivision.lean)
- [Noetherian.lean](Noetherian.lean)
- [ThirtyNextChart.lean](ThirtyNextChart.lean)
- [ThirtyNextDifference.lean](ThirtyNextDifference.lean)
- [ThirtyDual.lean](ThirtyDual.lean)

This folder contains 3 relocated question-specific proof modules. Reused dependencies remain in [Shared](../../Shared/README.md); they are not duplicated. The [layout manifest](../../../layout-manifest.json) records every old and new source path. Existing theorem names are unchanged.

From the repository root, build this question with:

```bash
lake build LocalPerfectoid.Questions.Q30.Solution
```

The main `bash verify.sh` command builds all main-project questions and runs the module-origin axiom audit.

[All forty questions](../README.md) · [Statement scope](../../../STATEMENTS.md) · [Original Problem 30](https://scripts.mit.edu/~kedlaya/wiki/index.php?title=The_Nonarchimedean_Scottish_Book#Problem_30)
