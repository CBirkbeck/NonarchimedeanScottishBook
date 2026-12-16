# Problem 25 — Perfectoid dynamical towers

On a sheafy tilde-limit admitting any cover by stably uniform charts, perfectoidness is equivalent to existence of a perfectoid tilde-limit. The stable cover and the cover with dense finite-stage sections may be unrelated. For an arbitrary self-map of an analytic adic space, existence of a perfectoid tilde-limit is equivalent to a cover of the path space by independently chosen complete uniform Tate charts, with dense finite-level sections and the intrinsic power test on their paths. Lean constructs the overlap maps and the global limit, proves the universal property for perfectoid sources and proves uniqueness up to unique isomorphism. The test still requires local charts. For arbitrary dynamics on a sheafy pre-adic space, a prescribed sheafy cone with the path homeomorphism is a perfectoid tilde-limit exactly when it admits a dense affinoid cover satisfying the pathwise section test and boundedness of the integral finite-level values. There is also a rank-one test. Given a sheafy path cone with a stably uniform affinoid cover admitting dense sections from finite levels, and a cover of the base by strict affinoids completely invariant under positive iterates, Lean proves that the cone is perfectoid exactly when the bounded reduction tests hold on all return maps. The approximation cover is arbitrary. For a stationary finite strict affinoid tower the prescribed sheafy limit can be covered by locally dense uniform charts. Lean proves an isomorphism with the globally dense model when the criterion holds, including automatic affinoidness for a perfectoid limit. Lean proves the bounded generic-field criterion for finite endomorphisms of nonzero strict affinoids over perfectoid fields. It detects existence and perfectoidness on a prescribed locally dense uniform sheafy affinoid model, equivalently perfectoidness of its rank-one completed residue fields. The proof identifies that model with the globally dense perfectoid one when the test holds. On the stabilized reduced image one rank-one completed residue field per component of the canonical reduction suffices. The bounded reduction test does not cover general rigid spaces.

[Comparison on a prescribed model](SeparateCovers.lean) allows a stably uniform affinoid cover unrelated to the one with dense pullbacks. On such a sheafy tilde-limit of analytic adic dynamics, perfectoidness is equivalent to existence of any perfectoid tilde-limit. The proof gives the universal property for sources admitting a uniform affinoid basis.

[The existence criterion](LocalExistence.lean) applies to an arbitrary endomorphism of an analytic adic space. A perfectoid tilde-limit exists exactly when every path has a neighbourhood presented by a complete uniform Tate pair mapping compatibly to all levels, with a homeomorphism onto that neighbourhood, dense pullbacks and the pathwise power test. The presentations are independent. They need no prior sheafiness. Lean [constructs the overlap maps](GeneralOverlap.lean) and [glues the charts](PathsExist.lean). The resulting limit is [universal for perfectoid sources](PathUniversal.lean) and unique up to unique isomorphism over the tower. This local criterion still calls for presentations of the path neighbourhoods.

[The general path criterion](PathCover.lean) works for any self-map of a sheafy pre-adic space. On a prescribed sheafy cone with the path homeomorphism, perfectoidness together with tilde-limit density is equivalent to a cover by complete sheafy Tate affinoids with dense pullbacks satisfying two tests. On the paths through each chart one checks a parameter and Frobenius congruences on sections of finite-stage opens. One also checks boundedness in the chart of the finite-stage values integral at every path. A [rank-one version](PowerCover.lean) uses a different boundedness test. Both allow nonuniform charts at the outset. The statement still needs a cone.

[The test on the ambient tower](TildeCriterion.lean) starts with a prescribed sheafy cone, the path homeomorphism and a stably uniform affinoid cover with dense pullbacks from arbitrary opens at finite levels. If the base admits the periodic affinoid cover, the return-map tests are equivalent to perfectoidness of the space. [The residue-field proof](PerfectPeriodic.lean) allows the original approximation charts to differ from the perfectoid charts.

[The return-map criterion](PeriodicAtlas.lean) extends to nonaffinoid dynamics on a cover by strict affinoid opens completely invariant under possibly different positive iterates. For a prescribed sheafy cone with the path homeomorphism it tests local density on perfectoid charts. The local tests give a perfectoid space with affinoid perfectoid chart preimages. Existence of such a cover and cone for general rigid dynamical systems is not assumed to follow from finiteness.

[The atlas criterion](AtlasCriterion.lean) tests a prescribed sheafy limit of the stationary tower of a finite endomorphism of a nonzero strict affinoid over a perfectoid field. Given a path homeomorphism and compatible pullbacks, a locally dense perfectoid atlas exists exactly when there is a locally dense uniform atlas and the generic-field condition holds. [Gluing the comparison](AtlasComparison.lean) proves automatic affinoidness and global density in the perfectoid case. The finite stages are still affinoid.

For every nonzero strict affinoid over a perfectoid field and every finite endomorphism, [Stable.affinoid_iff](GaussStability.lean) proves that the bounded generic-field test on the stabilized canonical reduction is equivalent to existence of a globally dense perfectoid affinoid tilde-limit. This includes mixed characteristic, nilpotents and noninjective maps. The [proof](../../../notes/Problem25Affinoid.md#the-bounded-test-from-stability-of-the-gauss-fraction-fields) includes Gauss field stability in mixed characteristic. The [local criterion](LocalCriterion.lean) gives the same existence test for perfectoid charts through each path with dense pullbacks of sections on arbitrary finite-stage opens. On the reduced stabilized image [one rank-one point per component](FiniteResidues.lean) of the canonical reduction suffices to test perfectoidness of the completion by completed residue fields. See the [proof](../../../notes/Problem25Affinoid.md#a-finite-test-by-completed-residue-fields). On a [prescribed uniform sheafy affinoid model](ModelCriterion.lean) with the path homeomorphism and local approximation of scalar restrictions, the criterion detects perfectoidness of that model. It is also equivalent to [perfectoidness of the rank-one completed residue fields](ModelResidue.lean) of that model. When it holds, the stage images are globally dense. General rigid spaces remain outside this theorem.

An invariant presentation with initial ideal $J$ computes the generic-field test on the polynomial quotient by $\sqrt J$. A positive power preserves the test as well as existence of a globally dense perfectoid affinoid tilde-limit. See [FormalFinal.lean](FormalFinal.lean) and the [proof](../../../notes/Problem25Affinoid.md#computing-the-field-test-on-the-polynomial-model).

The bounded test also works with a nonradical initial ideal if some iterate of a lift kills the nilpotent special-fibre directions. The proof gives a stopping rule for this condition. See [FormalExtension.lean](FormalExtension.lean) and the [proof](../../../notes/Problem25Affinoid.md#the-bounded-test-from-a-nonreduced-model).

[DigitTest.lean](DigitTest.lean) tests a single iterate on the coordinate images of any strict presentation by finitely many equations with power-bounded unknowns. The depth can be chosen before the endomorphism. The theorem does not bound the iterate.

[Precision.lean](Precision.lean) works on the original power-bounded ring. [Criterion.lean](Criterion.lean) proves the generic-field test using an iterate image after finite Galois base change. See [the affinoid proof](../../../notes/Problem25Affinoid.md).

[ArbitraryExtension.lean](ArbitraryExtension.lean) proves invariance of the affinoid limit criterion under any finite extension of the ground field. [FieldExtension.lean](FieldExtension.lean) proves perfectoidness of finite normed field extensions.

[InitialIdeal.lean](InitialIdeal.lean) and [RegularModel.lean](RegularModel.lean) prove sufficient polynomial tests for a distinguished presentation after any finite scalar extension.

[ClosureFinal.lean](ClosureFinal.lean) proves the geometric comparison. [ClosureQuotient.lean](ClosureQuotient.lean) reduces the bounded criterion to the classical quotient-norm theorem. See [the proof](../../../notes/Problem25Affinoid.md#a-comparison-over-the-completed-algebraic-closure).

See the [proof guide](../../../notes/SevenQuestions.md) for the hypotheses and the remaining steps.

[Challenge.lean](Challenge.lean) states the comparison proved in [Solution.lean](Solution.lean) by `ScottishBook.Question25.solution`.

## The affinoid test

[Generic.lean](Generic.lean) and [Degree.lean](Degree.lean) construct the fields of the minimal primes, the action and the bound on the iterate. [Affinoid.lean](Affinoid.lean) treats distinguished quotients. [Stationary.lean](Stationary.lean) constructs the completed analytic tower with no multiplicative norm assumption. [Necessary.lean](Necessary.lean) and [Paths.lean](Paths.lean) give the implications for arbitrary reduced strict affinoids. [The proof](../../../notes/Problem25Affinoid.md) distinguishes global and local density.

## Further proofs

- [TwentyFivePoint.lean](TwentyFivePoint.lean)
- [Permutation.lean](Permutation.lean)
- [TwentyFiveComponents.lean](TwentyFiveComponents.lean)
- [TwentyFiveSingular.lean](TwentyFiveSingular.lean)

Build with `lake build LocalPerfectoid.Questions.Q25.Solution` from the repository root.

[All forty questions](../README.md) · [Statement scope](../../../STATEMENTS.md)
