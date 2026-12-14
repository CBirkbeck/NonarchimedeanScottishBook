# The hypotheses in Problem 2

Problem 2 asks whether $A$ is perfectoid when $\mathrm{Spa}(A,A^+)$ is a perfectoid space. The answers for uniform, stably uniform and sheafy rings are in the [folder for Question 2](LocalPerfectoid/Questions/Q02/README.md), and the formal statements are in its [challenge file](LocalPerfectoid/Questions/Q02/Challenge.lean).

If $(A,A^+)$ is sheafy, the hypothesis needs no explanation. This covers the positive result in characteristic $p$ and the stably uniform counterexample in mixed characteristic. If $(A,A^+)$ is not sheafy, $\mathrm{Spa}(A,A^+)$ is not an adic space. This file explains the hypothesis in that case, which is needed for the uniform counterexamples.

## Reading the sources

1. [The Nonarchimedean Scottish Book, Problem 2](https://scripts.mit.edu/~kedlaya/wiki/index.php?title=The_Nonarchimedean_Scottish_Book#Problem_2). In the entry of 17 December 2015 the hypothesis is phrased in terms of the space. In his comment of 18 December, Kedlaya points to Buzzard–Verberkmoes Proposition 13 as the existing counterexample. He then raises uniformity and stable uniformity as additional hypotheses. He singles out sheafiness in characteristic p as a positive case.
2. [Buzzard–Verberkmoes, *Stably uniform affinoids are sheafy*, §4.2, p. 8](https://arxiv.org/pdf/1404.7020#page=8). Proposition 13 treats a nonsheafy presentation. Immediately afterwards they attribute the uniform question to Scholze and formulate it for a complete uniform ring with a rational cover by perfectoid pieces. Stable uniformity is a separate question.
3. [Kedlaya–Liu, *Relative p-adic Hodge theory: Foundations*, Proposition 3.1.16 and Remark 3.1.17, p. 71](https://arxiv.org/pdf/1301.0792#page=71). For the characteristic-p question the local algebras are perfect uniform and Scholze's proposed extra hypothesis is uniformity. Sheafiness suffices for the positive result. See also [Remarks 3.6.27–28](https://arxiv.org/pdf/1301.0792#page=100) for the separate mixed-characteristic discussion.
4. [Kedlaya–Liu, Definition 8.2.3 and Remark 8.2.4](https://arxiv.org/pdf/1301.0792#page=159) explain the associated preadic affinoid functor for a general pair. The point of the distinction is that this functor can be an adic space even when the original presentation is nonsheafy. [Definition 8.3.1](https://arxiv.org/pdf/1301.0792#page=166) gives the open-cover criterion.

## The uniform example in characteristic $p$

The file [Problem.lean](LocalPerfectoid/Shared/Problem.lean) imports only Tau Ceti and Mathlib. The theorem `LocalPerfectoid.solution` in [Solution.lean](LocalPerfectoid/Shared/Solution.lean) has no input besides a natural number and its primality. It proves the existence of all the following data in a single statement.

| Condition | How it is checked |
| --- | --- |
| Genuine complete uniform Tate Huber pair | A commutative domain of characteristic p carries one compatible uniform additive group and topological ring structure. It is Hausdorff, complete and Tate. The power-bounded subring is bounded. The plus ring is the power-bounded subring itself. |
| Honest rational cover | The adic spectrum is nonempty. All eight numerator sets generate the unit ideal. Their rational subsets cover all continuous valuations in the spectrum, including valuations of higher rank. |
| Completed local rings | For every pair of definition, the perfectoid predicate holds on Tau Ceti's `ratLoc`. This is the separated completion of the localisation away from the denominator for the rational localisation topology. |
| Failure on the original ring | An element has no p-th root. The original ring is also proved nonperfectoid at every prime. |

The additional theorem `LocalPerfectoid.ScottishBook.uniform_counterexample` in [ScottishBook.lean](LocalPerfectoid/Shared/ScottishBook.lean) derives the geometric version from `solution`. It verifies that the original pair defines a pre-adic space in Tau Ceti's sense. It constructs eight rational opens with supremum the whole spectrum. On every nonempty one the restriction is **isomorphic as a pre-adic space**, including the presheaf of complete topological rings and the stalk valuations, to an affinoid with a nonzero perfect uniform perfectoid ring. Its canonical plus subring is a ring of integral elements and the model presheaf satisfies the sheaf condition. The proof uses `restrictSpaBasicOpenIso`. It also uses the homeomorphism on adic spectra to obtain a point in each model of a nonempty open. Thus a zero localisation could only account for an empty open.

The new theorem proves that **the same ring is not stably uniform and its original structure presheaf is not a sheaf**. In [Descent.lean](LocalPerfectoid/Shared/Descent.lean) the local p-th roots are unique. The rational intersections have perfect section rings, so the roots agree. The sheaf condition would glue the roots, and uniqueness of gluing would identify the p-th power with the original element. The global sections of the original presheaf are identified with the given complete ring. This contradicts the missing root. The stable uniformity criterion then rules out stable uniformity.

## The associated perfectoid space in the uniform examples

The Lean theorem supplies the rational cover and the restricted pre-adic spaces. For the associated space in the functorial convention of Kedlaya–Liu, the last step uses the cited definitions. The rational localisations give a covering family in the rational site. After sheafification the corresponding subfunctors are open subspaces and still cover. Each is already represented by a sheafy perfectoid affinoid. This supplies a perfectoid atlas for the associated space. The identification with that functorial construction is a mathematical interpretation outside the Lean files.

In terminology where the original presheaf must itself be a sheaf before calling the presentation an adic space, one must say that this **pre-adic** spectrum has a cover by perfectoid rational opens. Claiming it is a globally sheafy affinoid counterexample would contradict the theorem. The equal-characteristic result holds for every prime. A separate [mixed-characteristic theorem](LocalPerfectoid/Questions/Q02/MixedGluing.lean), `problem2_mixed_obstruction`, gives the corresponding pre-adic example over each $\mathbf C_p$. The proof includes both [rational localisation stability](LocalPerfectoid/Shared/PerfectoidStable.lean) for arbitrary perfectoid Tate rings and a direct failure of the sheaf condition in the example. In each characteristic the index set of the cover has eight members. The formal geometric statements require the model isomorphism on every nonempty member, with no requirement that all eight be distinct or nonempty.

Stable uniformity excludes both examples. [StableDescent.lean](LocalPerfectoid/Shared/StableDescent.lean) proves positive descent for sheafy or stably uniform presentations in characteristic $p$. The new example addresses the mixed-characteristic variants separately.

## Further descent analysis

[LocalUniformity.lean](LocalPerfectoid/Questions/Q02/LocalUniformity.lean) now formalizes the reduction in Kedlaya–Liu, Foundations, Remark 2.8.11: under a perfectoid rational cover, the original complete presentation is sheafy if and only if it is stably uniform. The two hypotheses therefore agree in this setting.

[CechCriterion.lean](LocalPerfectoid/Questions/Q02/CechCriterion.lean) proves a sufficient quantitative descent theorem. With compatible scalar roots and the specified spectral gauges, an isometric Čech equalizer is perfectoid if its image-lifting constant $c$ satisfies $c^p|p|<1$. Ordinary strict exactness supplies a finite constant but not that inequality. The [Question 2 research note](LocalPerfectoid/Questions/Q02/Research.md) gives the exact hypotheses, proof, known positive cases from the book's comments, and the applicability of later work on semistable models. The [sharper splitting estimate](notes/Problem2Gap.md) puts the threshold for a two-chart cover over $\mathbf C_p$ at $p^{p/(p-1)}$. The [proposed example](notes/Problem2Sheafy.pdf) attains this threshold. Its tilted difference image is dense and proper.
