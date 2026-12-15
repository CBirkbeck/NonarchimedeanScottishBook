# Problem 9 — Finite étale extension and stable uniformity

**No in general, yes for Tate rings.** The [counterexample](NineMain.lean) is nonanalytic. [TateAscent.lean](TateAscent.lean) proves finite étale ascent for Tate rings with the module topology. The theorem `problem9_tate_ascent` applies to all rational sections of Tate Huber pairs. With faithful flatness, `problem9_tate_iff` combines it with [descent](Descent.lean). Neither result requires completeness or separatedness. The [note](../../../notes/Problem9Tate.md) gives a further argument for analytic Huber rings.

## Cutting branches

Let $A$ be a uniform Tate ring and $b$ a root of an integral polynomial $P$ with one coefficient equal to one and $P'(b)$ a unit. [BranchQuotient.lean](BranchQuotient.lean) proves that the algebraic quotient of the restricted series ring by $T-b$ is uniform. On complete Hausdorff rings multiplication by $T-b$ is a closed embedding. [BranchUniform.lean](BranchUniform.lean) proves uniformity directly for the completed rational chart. [BranchFamily.lean](BranchFamily.lean) handles simultaneous roots and adjoining a fraction to an existing chart. These results allow arbitrary leading coefficients and ramification at other roots. The [integral argument](RootBound.lean) works directly with power-bounded elements.

## Rational neighbourhoods and binary descent

[Neighbourhood.lean](Neighbourhood.lean) proves `ScottishNine.Branch.etale_neighbourhood`. Let $R/A$ be finite étale with continuous structure map, where $A$ is complete Hausdorff Tate and $R$ is Tate. Fix $g,f_i$ in $R$ and a unit $q$ of $A$. Each base point has a rational neighbourhood on which the successive equations $gX=q$ and $gT_i=f_i$ give closed embeddings and uniform algebraic quotients in every complete Hausdorff uniform Tate algebra realizing the neighbourhood bounds. The proof constructs all perturbations, relations and bounds.

[DescendSteps.lean](DescendSteps.lean) descends those assertions through any strict binary cut of complete Tate rings. [LaurentTree.lean](LaurentTree.lean) refines the cover of the base by a finite tree of Laurent cuts. [LaurentCover.lean](LaurentCover.lean) proves strict exactness for the base and [EtaleCut.lean](EtaleCut.lean) transports it to the finite projective algebra. [GlobalSteps.lean](GlobalSteps.lean) performs descent for the whole graph. No stably uniform splitting cover is assumed.

[GraphComparison.lean](GraphComparison.lean) uses the universal property to identify the last quotient with the requested completed localization. [Completion.lean](Completion.lean) transfers finite étaleness and the module topology to separated completions.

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
- [Realize.lean](Realize.lean)
- [GraphComparison.lean](GraphComparison.lean)
- [LaurentTree.lean](LaurentTree.lean)
- [EtaleCut.lean](EtaleCut.lean)
- [LaurentCover.lean](LaurentCover.lean)
- [TensorSteps.lean](TensorSteps.lean)
- [GlobalSteps.lean](GlobalSteps.lean)
- [Completion.lean](Completion.lean)
- [TateAscent.lean](TateAscent.lean)

This folder contains 13 relocated question-specific proof modules. Reused dependencies remain in [Shared](../../Shared/README.md); they are not duplicated. The [layout manifest](../../../layout-manifest.json) records every old and new source path. Existing theorem names are unchanged.

From the repository root, build this question with:

```bash
lake build LocalPerfectoid.Questions.Q09.Solution
```

The main `bash verify.sh` command builds all main-project questions and runs the module-origin axiom audit.

[All forty questions](../README.md) · [Statement scope](../../../STATEMENTS.md) · [Original Problem 9](https://scripts.mit.edu/~kedlaya/wiki/index.php?title=The_Nonarchimedean_Scottish_Book#Problem_9)
