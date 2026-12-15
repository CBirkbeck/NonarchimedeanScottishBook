# Problem 9 — Finite étale extension and stable uniformity

**Status:** new counterexample.

The general Huber-pair question has a negative answer. The Lean example is non-Tate and nonanalytic. The [analytic proof for review](../../../notes/Problem9Tate.md) gives a positive result for Tate rings and more generally for analytic Huber rings. It includes incomplete presentations by comparing completed rational rings. The [descent theorem](Descent.lean) is checked for faithfully flat finite étale maps of Tate Huber pairs. The underlying module argument works for every faithfully flat projective algebra with the module topology. Lean proves ascent for split covers and for covers split by an independently stably uniform, faithfully flat finite étale algebra. [PerfectAscent.lean](PerfectAscent.lean) proves ascent for every finite étale cover over a complete Hausdorff perfect Tate ring in characteristic $p$. [PerfectRetract.lean](PerfectRetract.lean) allows any Tate base admitting a continuous module retraction from such a ring. General Tate ascent still requires proof in Lean.

## Cutting branches

Let $A$ be a uniform Tate ring and $b$ a root of an integral polynomial $P$ with one coefficient equal to one and $P'(b)$ a unit. [BranchQuotient.lean](BranchQuotient.lean) proves that the algebraic quotient of the restricted series ring by $T-b$ is uniform. On complete Hausdorff rings multiplication by $T-b$ is a closed embedding. [BranchUniform.lean](BranchUniform.lean) proves uniformity directly for the completed rational chart. [BranchFamily.lean](BranchFamily.lean) handles simultaneous roots and adjoining a fraction to an existing chart. These results allow arbitrary leading coefficients and ramification at other roots. The [integral argument](RootBound.lean) works directly with power-bounded elements.

## Rational neighbourhoods and binary descent

[Neighbourhood.lean](Neighbourhood.lean) proves `ScottishNine.Branch.etale_neighbourhood`. Let $R/A$ be finite étale with continuous structure map, where $A$ is complete Hausdorff Tate and $R$ is Tate. Fix $g,f_i$ in $R$ and a unit $q$ of $A$. Each base point has a rational neighbourhood on which the successive equations $gX=q$ and $gT_i=f_i$ give closed embeddings and uniform algebraic quotients in every complete Hausdorff uniform Tate algebra realizing the neighbourhood bounds. The proof constructs all perturbations, relations and bounds.

[DescendSteps.lean](DescendSteps.lean) descends those assertions through any strict binary cut of complete Tate rings. General ascent still requires the global covering argument and identification with the requested completed rational rings.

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
- [Branch.lean](Branch.lean)
- [RootBound.lean](RootBound.lean)
- [Strict.lean](Strict.lean)
- [BranchQuotient.lean](BranchQuotient.lean)
- [BranchUniform.lean](BranchUniform.lean)
- [BranchFamily.lean](BranchFamily.lean)
- [Coordinates.lean](Coordinates.lean)
- [Normalization.lean](Normalization.lean)
- [Perturb.lean](Perturb.lean)
- [FibreRelation.lean](FibreRelation.lean)
- [LaurentDescent.lean](LaurentDescent.lean)
- [Steps.lean](Steps.lean)
- [LocalSteps.lean](LocalSteps.lean)
- [DescendSteps.lean](DescendSteps.lean)
- [Neighbourhood.lean](Neighbourhood.lean)

This folder contains 13 relocated question-specific proof modules. Reused dependencies remain in [Shared](../../Shared/README.md); they are not duplicated. The [layout manifest](../../../layout-manifest.json) records every old and new source path. Existing theorem names are unchanged.

From the repository root, build this question with:

```bash
lake build LocalPerfectoid.Questions.Q09.Solution
```

The main `bash verify.sh` command builds all main-project questions and runs the module-origin axiom audit.

[All forty questions](../README.md) · [Statement scope](../../../STATEMENTS.md) · [Original Problem 9](https://scripts.mit.edu/~kedlaya/wiki/index.php?title=The_Nonarchimedean_Scottish_Book#Problem_9)
