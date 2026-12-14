# Problem 2 — Locality of perfectoidness

**Status.** [Lean proves the negative answer](PerfectoidSpace.lean) for stably uniform sheafy presentations in mixed characteristic at every prime, including two.

The question asks whether a complete Tate Huber pair `(A, A⁺)` whose associated space is perfectoid must have a perfectoid ring `A`. The [case audit and proof note](Research.md) distinguishes every variant mentioned in the book. The earlier Lean counterexamples have nonsheafy presentations. [SCOPE.md](../../../SCOPE.md) explains the associated-space convention and the boundary of the Lean geometric statements.

| Hypothesis | Answer and status |
| --- | --- |
| No uniformity assumption | Negative already in Buzzard–Verberkmoes, Proposition 13. |
| Uniform, characteristic `p` | Negative; the complete uniform domain here has a perfectoid rational cover and fails sheafiness. |
| Uniform, mixed characteristic | Negative; the corresponding example exists over every `ℂ_p` and also fails sheafiness. |
| Sheafy or stably uniform, characteristic `p` | Positive; the known descent argument is formalized in `Shared/StableDescent.lean`. |
| Sheafy or stably uniform, mixed characteristic | Negative. [`negative_answer`](PerfectoidSpace.lean) gives examples over every $\mathbf C_p$. The theorem `perfectoid_space_over` works over every complete algebraically closed nonarchimedean field of mixed characteristic. |
| Sheafy, with affinoid perfectoid tilt | Positive by the existing affinoid-untilt theorem. |
| An affinoid subdomain of one affinoid perfectoid space | Positive by Kedlaya's 10 September 2020 observation, with the actual affinoid presentation and its global sections. |

## Challenge and solution

- [Challenge.lean](Challenge.lean) states the exact target as a proposition, without importing this question's final proof module.
- [Solution.lean](Solution.lean) imports the existing proofs and checks the target using the declarations below.

- `ScottishBook.Question02.solution`

The challenge displays the quantified ring structures, the failure of Frobenius and perfectoidness, and all eight completed rational localisations and the covering condition. It imports upstream definitions and no final proof module. Its target is the uniform characteristic-`p` counterexample. The new two-chart example has a separate [statement and proof](PerfectoidSpace.lean) using `ScottishBook.Question26.IsPerfectoidSpace` from the independent [Question 26 statement](../Q26/Challenge.lean).

## The two-chart example

The [standalone proof](../../../notes/Problem2Sheafy.md) changes the gluing map on a perfectoid circle. The tilted difference has dense proper image, while the untilted difference admits bounded linear splittings. Section 5 recovers the completed Laurent charts and §6 proves stable uniformity. The optimal splitting constant attains the critical value in the [gap theorem](../../../notes/Problem2Gap.md).

The [Lean proof guide](../../../notes/Problem2Lean.md) explains the direct signed construction. The main theorem is [`ScottishBook.Question02.negative_answer`](PerfectoidSpace.lean). The stronger description of the two charts is [`ScottishBook.Question02.Toric.sheafy_over`](Sheafy.lean). Its [geometric conclusion](Geometric.lean) includes nonemptiness, failure of perfectoidness at every prime and, for every pair of definition, an adic space whose restrictions to the nonempty members of a two-open rational cover have perfectoid affinoid models.

[Disc.lean](Disc.lean) and [MonomialTowers.lean](MonomialTowers.lean) construct the disc, the overlap and the corrected torus towers. [AnnulusRing.lean](AnnulusRing.lean) constructs the completed annulus with two endpoint norms. [Generation.lean](Generation.lean) and [LastIndex.lean](LastIndex.lean) verify generation and the coefficient tests, discharging the hypotheses of the [two-root criterion](DeepCriterion.lean). [DeepEstimate.lean](DeepEstimate.lean) bounds the quadratic error even at two. [SecondRoot.lean](SecondRoot.lean) and [DeepObstruction.lean](DeepObstruction.lean) exclude two successive integral roots modulo $p$.

[Twist.lean](Twist.lean) constructs the corrected unit towers. [Triangular.lean](Triangular.lean) proves density of the changed restriction by recovering the old variables one stage at a time. [TwistDegrees.lean](TwistDegrees.lean) proves the coefficient tests for powers of either sign. The underlying [toric criterion](ToricCriterion.lean) also applies when the density and coefficient tests are obtained by other means.

[`Square.Strict.perfectoid_cover`](LaurentRecovery.lean) reduces a cover by two perfectoid completed rational localisations to two local bijectivity tests on restricted-series quotients. [Endpoints.lean](Endpoints.lean) and [CoefficientShift.lean](CoefficientShift.lean) discharge these tests using the coefficient hypotheses. The valuations in the cover can have arbitrary rank.

[BinomialCarry.lean](BinomialCarry.lean) checks the constant coefficient cancellation in characteristic $p$ and the exceptional coefficient congruence in mixed characteristic.

[Presented.stable](StableSquare.lean) proves an independent statement at every prime. In any continuous exact difference square of complete Hausdorff Tate rings with perfectoid local terms, the base is stably uniform and sheafy. [Iterate.lean](Iterate.lean) proves preservation of the presentation under Laurent localisation. The final argument handles arbitrary finite sets of rational inequalities.

## Further checked descent results

- [LocalUniformity.lean](LocalUniformity.lean) proves `LocalPerfectoid.ScottishBook.sheafy_iff_stably_uniform_of_perfectoid_rational_cover`. Its intermediate theorem allows a cover by stably uniform coordinate rings. This formalizes Kedlaya–Liu, Foundations, Remark 2.8.11.
- [CechCriterion.lean](CechCriterion.lean) proves `ScottishBook.Question02.CechCriterion.perfectoid_of_small_cech_lifting`. For an explicitly specified isometric equalizer of contractive ring maps, it proves perfectoidness when the lifting bound `c` satisfies `c ^ p * |p| < 1`. Compatible pseudouniformiser roots, uniformity, completeness, and all norm and equalizer hypotheses are explicit. The theorem does not infer this bound from sheafiness.
- [Research.md](Research.md) gives the quantitative criterion, the known geometric positive cases, and Tongmu He's 2024 theorem for filtered limits of semistable affine models.

## Proof code

- [Solution.lean](../../Shared/Solution.lean)
- [ScottishBook.lean](../../Shared/ScottishBook.lean)
- [StableDescent.lean](../../Shared/StableDescent.lean)
- [MixedResults.lean](../../Shared/MixedResults.lean)
- [MixedGluing.lean](MixedGluing.lean)
- [MixedSpace.lean](../../Shared/MixedSpace.lean)

This folder contains the relocated mixed-characteristic gluing proof and the two additional descent modules. Reused dependencies remain in [Shared](../../Shared/README.md). The [layout manifest](../../../layout-manifest.json) records every relocated source path. Existing theorem names are unchanged.

From the repository root, build this question with:

```bash
lake build +LocalPerfectoid.Questions.Q02.Solution:elabArts
```

The main `bash verify.sh` command builds all main-project questions and runs the module-origin axiom audit.

[All forty questions](../README.md) · [Statement scope](../../../STATEMENTS.md) · [Original Problem 2](https://scripts.mit.edu/~kedlaya/wiki/index.php?title=The_Nonarchimedean_Scottish_Book#Problem_2)
