# Problem 18 — The trace test on a completed tower

**Status:** partial. The trace and power tests are exact. They express perfectoidness of the completed union as solvability of equations on the finite stages. No condition on the local system itself is given, such as one in terms of its Sen operator or of descent to a smaller base.

Starting with sheaf quotients by powers of p and locally finite free trivializations at cofinally many levels through each point, Lean constructs the full finite étale frame tower and proves the trace criterion for the completed union. This holds on the small analytic étale site of complete Hausdorff stably uniform Tate pairs with locally varying ranks and arbitrary p-torsion. The spectrum comparison includes rational opens. When the completed pair is sheafy its adic spectrum represents the sheaf of compatible frames over the entire small analytic étale site. The trace condition supplies such a target with a perfectoid coordinate ring. The universal property also holds on all perfectoid test spaces. Over a connected base the connected Galois tower cut out by monodromy and the full frame tower have equivalent perfectoidness tests. Perfectoidness ascends along any compatible morphism of finite étale towers over the base. For towers of arbitrary Tate rings with embedding transitions the spectral completion is tested by traces on the uniformizations of the stages. The spectrum comparison and the universal property on complete uniform pairs allow nonuniform stages. For continuous representations the equivalence with the kernel tower holds even over nonuniform connected Tate bases. For all sequences of complete Hausdorff Tate pairs the trace and power tests work directly on the original rings, with noninjective transitions and arbitrary compatible plus rings. No uniformity, reducedness or finiteness of the levels is needed. A prescribed dense total pair with the lifting condition on projections is perfectoid exactly when the trace test holds and the union of integral images is bounded. The tower of all vectors of the local system, including zero, has perfectoid completed total ring exactly when the base is perfectoid.

On a connected affine base the [finite étale pair site](PairSite.lean) uses joint surjectivity on actual adic spectra. [The frame theorem](PairFrames.lean) for sheaves on this site works for any complete Hausdorff Tate base. It constructs the representation and both trace tests without assuming stable uniformity. When finite étale pairs over the base are sheafy, in particular for [strongly noetherian bases](PairRealize.lean), [ambient pullbacks](PairPullback.lean) give [restriction from the small analytic étale site](PairRestriction.lean). The [analytic tower theorem](PairTower.lean) constructs finite étale surjections from systems whose restrictions have free finite fibres and epimorphic transitions. Here the representing property is on finite étale pair tests. See the [proof and precise scope](../../../notes/Problem18Beyond.md).

For a [prescribed complete Hausdorff total pair](TotalRing.lean) with dense union of the level images, suppose each projection of each compatible path of adic points lifts to a point of the total pair. The lifting point may depend on the level. Its total ring is perfectoid exactly when the trace test holds on the original stages and the union of images of their plus rings is bounded. See the [comparison](../../../notes/Problem18Adic.md#a-prescribed-total-ring).

For the [tower of vectors](VectorBundle.lean), including the zero vector, perfectoidness of the completed pair is equivalent to perfectoidness of the base. The compatible zero sections give a retraction. Lean constructs the tower from sheaves on the same small étale site as for frames. See the [two interpretations](../../../notes/Problem18Adic.md#the-literal-space-of-vectors).

For sequences of complete Hausdorff Tate pairs [the original-stage theorem](PlusTrace.lean) needs only continuous transition maps preserving the plus rings. It gives equivalent trace and power tests on the given rings, allowing nilpotents, nonuniform stages, noninjective maps and arbitrary compatible plus rings. The [frame and kernel specializations](OriginalTrace.lean) use the original finite étale algebras. See the [proof](../../../notes/Problem18Adic.md#tests-on-the-original-stages-of-arbitrary-towers).

For embedding towers of arbitrary Tate rings, [the trace criterion](UniformTrace.lean) uses the uniformizations of the finite stages. The [spectrum comparison](Plus.lean) uses the original plus rings. For representations over connected Tate rings, even nonreduced ones, the [kernel and frame completions](KernelTotal.lean) are perfectoid simultaneously. See the [proof](../../../notes/Problem18Adic.md#towers-with-nonuniform-stages).

On a connected base [the monodromy theorem](Monodromy.lean) recovers the representation from finite free local systems with the sheaf quotient transitions. The spectral completion of the [connected Galois tower](OrbitGalois.lean) cut out by its level kernels is perfectoid exactly when the full frame completion is perfectoid. This also gives the same [trace test](OrbitComparison.lean) for both conventions. See the [proof](../../../notes/Problem18Adic.md#connected-monodromy-covers-and-full-frames).

[The completed frame theorem](CompletedFrames.lean) identifies maps over the base into the completed adic tower with compatible full frames, naturally on every small analytic étale test, when the completed pair is sheafy. The trace test supplies this sheafiness and a perfectoid coordinate ring. [The universal property](Universal.lean) also holds for compatible maps from any perfectoid space. See the [proof](../../../notes/Problem18Adic.md#representing-compatible-frames-on-the-entire-analytic-étale-site).

[The varying-rank frame theorem](CofinalQuotient.lean) constructs the finite étale frame tower, its natural equivalences on all tests and the trace test on the completed union. It starts with the sheaf cokernel conditions and finite free local trivializations at arbitrarily high levels through each point. Neither the ranks nor the chosen levels have to be constant. The total space convention here is the tower of full frames.

[The sheaf quotient theorem](QuotientReduction.lean) starts with locally constant finite free levels of fixed rank and the actual cokernel of $p^{n+1}$ on level $n+1$ as level $n$. [The transition theorem](TransitionTest.lean) proves equivalence with epimorphic transitions and with simultaneous local trivializations in which the maps are coefficient reduction.

[The full frame tower](Arbitrary.lean) and [trace criterion](TowerModulus.lean) apply over any complete Hausdorff stably uniform Tate pair. The input consists of locally constant finite free levels of fixed rank on the small analytic étale site with locally surjective transitions. The tower represents frames on every test. [The spectrum comparison](SuccessiveLimit.lean) includes rational opens. Connectedness and restrictions on the image of $p$ are unnecessary. The completion here is the spectral completed union of the full frame tower.

In the earlier connected-base construction the natural frame equivalences hold on every small étale test object, including disconnected tests. The transition maps on frames are coefficient reduction. See [FullSystem.lean](FullSystem.lean) and the [proof](../../../notes/Problem18Adic.md#frame-functor-on-the-entire-small-étale-site).

For a complete Hausdorff stably uniform Tate pair with connected $\operatorname{Spec} A$ and $p$ invertible or zero, the earlier frame tower and trace criterion start with arbitrary étale trivializations of each finite free level and locally surjective transitions. See [LocalSystem.lean](LocalSystem.lean) and the [proof](../../../notes/Problem18Adic.md#splitting-and-the-frame-tower).

Over a complete Hausdorff stably uniform Tate pair, the underlying set sheaf of every finite local system of abelian groups with fixed fibre on the full small analytic étale site is represented by a finite étale pair. This holds on disconnected bases. See [LiftTest.lean](LiftTest.lean) and the [proof](../../../notes/Problem18Adic.md#descent-on-arbitrary-small-étale-tests).

[Ordinary.lean](Ordinary.lean) glues finite étale pairs and their universal sections over ordinary opens. [LocalModel.lean](LocalModel.lean) applies this to arbitrary finite local systems on the full small étale site.

[LaurentSquare.lean](LaurentSquare.lean) verifies the actual Laurent square used by [Square.glue](CoverGlue.lean). See [finite étale descent](../../../notes/Problem18Patching.md) for the proof and the remaining comparison.

[Global.lean](Global.lean) passes from target-local affinoid presentations to a single finite étale pair, with no connectedness assumption on the base for this step.

[System.lean](System.lean) constructs and represents the frame tower from sheaves on the finite étale site. [Joint.lean](Joint.lean) identifies the covers by joint surjectivity on adic spaces.

[EtaleSystem.lean](EtaleSystem.lean) extends the construction to sheaves on the small étale site trivialized by finite étale covers. [Dominance.lean](Dominance.lean) refines general étale neighbourhoods.

[AffineLocal.lean](AffineLocal.lean) proves effective descent of finite étale representability on finite étale tests over affinoid opens.

See the [proof guide](../../../notes/SevenQuestions.md) for the hypotheses and the remaining steps.

## The frame tower

[FrameSet.lean](FrameSet.lean) and [Galois.lean](Galois.lean) start with a geometric point of a connected affine scheme $\operatorname{Spec} A$ and a continuous representation of its étale fundamental group on $\mathbf Z_p^d$. The frame sets are $\mathrm{GL}_d(\mathbf Z/p^{n+1})$, with the left action of monodromy. Reduction maps are surjective. The Galois equivalence realizes them as a tower of finite étale algebras with faithfully flat transitions, including when the covers are disconnected.

[Huber.lean](Huber.lean) equips these algebras with their natural finite module topologies over a complete Hausdorff uniform Tate base. When $p$ is invertible or zero, the trace test is necessary and sufficient for the perfectoidness of the completed union. For stably uniform bases the maps of adic spaces are finite étale surjections, for any choice of base plus ring. This uses the ascent theorem of Problem 9.

[Analytic.lean](Analytic.lean) constructs the topology using the union of the power-bounded subrings and a pseudo-uniformizer at the first level. [Plus.lean](Plus.lean) identifies the spectrum of the completion with the inverse limit for arbitrary compatible plus rings and descends each rational open. For frames the plus rings at finite levels are the integral closures of the chosen base plus ring. [Adic.lean](Adic.lean) works directly with the full subcategory of adic spaces over the base arising from finite étale algebras. It proves a topological group isomorphism on monodromy and the frame and trace results starting with this group's representations. For fixed-rank analytic local systems with locally surjective transitions see the full frame construction above.

## Challenge and solution

- [Challenge.lean](Challenge.lean) states the exact target as a proposition, without importing this question's final proof module.
- [Solution.lean](Solution.lean) imports the existing proofs and checks the target using the declarations below.

- `ScottishBook.Question18.solution`

The challenge may use shared definitions and supporting lemmas. It is an explicit target, not a separate Mathlib-only development or a Comparator certificate. The import-closure check verifies that the corresponding final proof module is absent from the challenge's dependencies.

## Proof code

- [Affinoid.lean](Affinoid.lean)
- [Completion.lean](Completion.lean)
- [EighteenTower.lean](EighteenTower.lean)
- [EighteenMain.lean](EighteenMain.lean)
- [EighteenEtale.lean](EighteenEtale.lean)

This folder contains 9 relocated question-specific proof modules. Reused dependencies remain in [Shared](../../Shared/README.md); they are not duplicated. The [layout manifest](../../../layout-manifest.json) records every old and new source path. Existing theorem names are unchanged.

From the repository root, build this question with:

```bash
lake build LocalPerfectoid.Questions.Q18.Solution
```

The main `bash verify.sh` command builds all main-project questions and runs the module-origin axiom audit.

[All forty questions](../README.md) · [Statement scope](../../../STATEMENTS.md) · [Original Problem 18](https://scripts.mit.edu/~kedlaya/wiki/index.php?title=The_Nonarchimedean_Scottish_Book#Problem_18)
