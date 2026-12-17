# Problem 9 — Finite étale extension and stable uniformity

The Huber-pair assertion fails in general. Stable uniformity ascends along every finite étale map with analytic base. Faithfully flat finite étale descent holds for arbitrary Huber pairs. Neither result needs completeness or separatedness. See [analytic ascent](AnalyticAscent.lean), [descent](AdicDescent.lean), the [counterexample](NineMain.lean) and the [mathematical proof](../../../notes/Problem9Tate.md).

## Cutting branches

Let $A$ be a uniform Tate ring and $b$ a root of an integral polynomial $P$ with one coefficient equal to one and $P'(b)$ a unit. [BranchQuotient.lean](BranchQuotient.lean) proves that the algebraic quotient of the restricted series ring by $T-b$ is uniform. On complete Hausdorff rings multiplication by $T-b$ is a closed embedding. [BranchUniform.lean](BranchUniform.lean) proves uniformity directly for the completed rational chart. [BranchFamily.lean](BranchFamily.lean) handles simultaneous roots and adjoining a fraction to an existing chart. These results allow arbitrary leading coefficients and ramification at other roots. The [integral argument](RootBound.lean) works directly with power-bounded elements.

## Rational neighbourhoods and binary descent

[Neighbourhood.lean](Neighbourhood.lean) proves `ScottishNine.Branch.etale_neighbourhood`. Let $R/A$ be finite étale with continuous structure map, where $A$ is complete Hausdorff Tate and $R$ is Tate. Fix $g,f_i$ in $R$ and a unit $q$ of $A$. Each base point has a rational neighbourhood on which the successive equations $gX=q$ and $gT_i=f_i$ give closed embeddings and uniform algebraic quotients in every complete Hausdorff uniform Tate algebra realizing the neighbourhood bounds. The proof constructs all perturbations, relations and bounds.

[DescendSteps.lean](DescendSteps.lean) descends those assertions through any strict binary cut of complete Tate rings. [LaurentTree.lean](LaurentTree.lean) refines the cover of the base by a finite tree of Laurent cuts. [LaurentCover.lean](LaurentCover.lean) proves strict exactness for the base and [EtaleCut.lean](EtaleCut.lean) transports it to the finite projective algebra. [GlobalSteps.lean](GlobalSteps.lean) performs descent for the whole graph. No stably uniform splitting cover is assumed.

[GraphComparison.lean](GraphComparison.lean) uses the universal property to identify the last quotient with the requested completed localization. [Completion.lean](Completion.lean) transfers finite étaleness and the module topology to separated completions.

## Analytic Huber rings

[The analytic induction](AnalyticInduction.lean) cuts at $c^2s$ in a relation $1=cs+z$ with $s$ topologically nilpotent. One side and the overlap make $s$ a unit. On the remaining side $z$ is a unit, allowing the generator $s$ to be dropped.

[TateGraph](TateGraph.lean) proves the closed ideal, uniform quotient and first Koszul exactness assertions for a simultaneous graph with any invertible base numerator. [AnalyticSeries](AnalyticSeries.lean) descends the first two assertions through each cut using the third on its overlap. [AnalyticGraph](AnalyticGraph.lean) proves the comparison with the actual completed rational ring. The final declarations are `ScottishNine.problem9_analytic_ascent`, `ScottishNine.problem9_analytic_iff` and `ScottishNine.problem9_huber_descent`.

## Challenge and solution

- [Challenge.lean](Challenge.lean) states the exact target as a proposition, without importing this question's final proof module.
- [Solution.lean](Solution.lean) imports the existing proofs and checks the target using the declarations below.

- `ScottishBook.Question09.solution`
- `ScottishBook.Question09.tate`
- `ScottishBook.Question09.analytic`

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
- [AnalyticOpen.lean](AnalyticOpen.lean)
- [AnalyticStrict.lean](AnalyticStrict.lean)
- [AnalyticImages.lean](AnalyticImages.lean)
- [AnalyticKoszul.lean](AnalyticKoszul.lean)
- [AnalyticCut.lean](AnalyticCut.lean)
- [AnalyticTensor.lean](AnalyticTensor.lean)
- [AnalyticSeries.lean](AnalyticSeries.lean)
- [SplitVariable.lean](SplitVariable.lean)
- [ScalarQuotient.lean](ScalarQuotient.lean)
- [Eliminate.lean](Eliminate.lean)
- [AnalyticStep.lean](AnalyticStep.lean)
- [GraphSteps.lean](GraphSteps.lean)
- [GraphTransport.lean](GraphTransport.lean)
- [TateGraph.lean](TateGraph.lean)
- [AnalyticBound.lean](AnalyticBound.lean)
- [AnalyticCharts.lean](AnalyticCharts.lean)
- [AnalyticLaurent.lean](AnalyticLaurent.lean)
- [AnalyticInduction.lean](AnalyticInduction.lean)
- [AnalyticGraph.lean](AnalyticGraph.lean)
- [AdicDescent.lean](AdicDescent.lean)
- [AnalyticCompletion.lean](AnalyticCompletion.lean)
- [AnalyticAscent.lean](AnalyticAscent.lean)

This folder contains 13 relocated question-specific proof modules. Reused dependencies remain in [Shared](../../Shared/README.md); they are not duplicated. The [layout manifest](../../../layout-manifest.json) records every old and new source path. Existing theorem names are unchanged.

From the repository root, build this question with:

```bash
lake build LocalPerfectoid.Questions.Q09.Solution
```

The main `bash verify.sh` command builds all main-project questions and runs the module-origin axiom audit.

[All forty questions](../README.md) · [Statement scope](../../../STATEMENTS.md) · [Original Problem 9](https://scripts.mit.edu/~kedlaya/wiki/index.php?title=The_Nonarchimedean_Scottish_Book#Problem_9)
