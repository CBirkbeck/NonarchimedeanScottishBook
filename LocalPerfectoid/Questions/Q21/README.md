# Problem 21 — Residue fields in a finite étale tower

At every prime a finite étale tower has a stably uniform sheafy completed limit with perfectoid completed residue fields everywhere. Neither the limit ring nor the adic space is perfectoid at any prime. Lean proves the inverse-limit homeomorphism and density of pullbacks on every rational open.

See the [geometric proof](../../../notes/Problem21Sheafy.md) for the Laurent cut estimate and the tilde-limit comparison. The original shared odd-prime example is a different construction.

## Challenge and solution

- [Challenge.lean](Challenge.lean) states the exact target as a proposition, without importing this question's final proof module.
- [Solution.lean](Solution.lean) imports the existing proofs and checks the target using the declarations below.

- `ScottishBook.Question21.counterexample`
- `ScottishBook.Question21.rootCriterion`
- `ScottishBook.Question21.tower`

The challenge may use shared definitions and supporting lemmas. It is an explicit target, not a separate Mathlib-only development or a Comparator certificate. The import-closure check verifies that the corresponding final proof module is absent from the challenge's dependencies.

## The sheafy tower

[Geometric.lean](Geometric.lean) proves the independent tower challenge over every perfectoid field of characteristic $p$ and supplies a field at every prime. [AdicAtlas.lean](AdicAtlas.lean) excludes all perfectoid affinoid charts at the specified point using global sections of the actual open subspace.

[BranchDivisor.lean](BranchDivisor.lean) splits the inequalities modulo the parameter. [DivisorBound.lean](DivisorBound.lean) proves bounded polynomial division on this quotient. [Propagate.lean](Propagate.lean) lifts the bound to each completed Laurent cut. [TameRoot.lean](TameRoot.lean) bounds coordinates by traces, and [StableRoot.lean](StableRoot.lean) handles rational data including at ramification. [SheafyTower.lean](SheafyTower.lean) applies this to the finite étale tower.

[AdicLimit.lean](AdicLimit.lean) constructs the cone of adic spaces and proves `ScottishTwentyOne.Gauss.tilde_limit`. [Tilde.lean](Tilde.lean) gives the homeomorphism and rational descent. [PointLift.lean](PointLift.lean) gives surjectivity. [Sections.lean](Sections.lean) proves density of finite-stage pullbacks on rational opens, even on any tail over a chosen rational model.

## Proof code

- [TwentyOneMain.lean](TwentyOneMain.lean) proves the strengthened [tower statement](TwentyOneQuestion.lean).
- [Stalk.lean](Stalk.lean)
- [Sheafification.lean](Sheafification.lean)
- [TwentyOneAtlas.lean](TwentyOneAtlas.lean)
- [ResidueCriterion.lean](ResidueCriterion.lean)
- [FibreStableResults.lean](../../Shared/FibreStableResults.lean)

This folder contains 1 relocated question-specific proof module. Reused dependencies remain in [Shared](../../Shared/README.md); they are not duplicated. The [layout manifest](../../../layout-manifest.json) records every old and new source path. Existing theorem names are unchanged.

From the repository root, build this question with:

```bash
lake build LocalPerfectoid.Questions.Q21.Solution
```

The main `bash verify.sh` command builds all main-project questions and runs the module-origin axiom audit.

[All forty questions](../README.md) · [Statement scope](../../../STATEMENTS.md) · [Original Problem 21](https://scripts.mit.edu/~kedlaya/wiki/index.php?title=The_Nonarchimedean_Scottish_Book#Problem_21)
