# Problem 18 — The trace test on a completed tower

Lean constructs the analytic frame tower and represents its frame functor on every small analytic étale test, starting from locally constant finite free levels with arbitrary étale trivializations and locally surjective transitions. Finite étale representability holds without connectedness. The frame and trace theorem assumes connected Spec of the base and p invertible or zero.

Under the connected-base hypotheses the natural frame equivalences hold on every small étale test object, including disconnected tests. The transition maps on frames are coefficient reduction. See [FullSystem.lean](FullSystem.lean) and the [proof](../../../notes/Problem18Adic.md#frame-functor-on-the-entire-small-étale-site).

For a complete Hausdorff stably uniform Tate pair with connected $\operatorname{Spec} A$ and $p$ invertible or zero, the frame tower and trace criterion now start with arbitrary étale trivializations of each finite free level and locally surjective transitions. See [LocalSystem.lean](LocalSystem.lean) and the [proof](../../../notes/Problem18Adic.md#splitting-and-the-frame-tower).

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

[Analytic.lean](Analytic.lean) constructs the topology using the union of the power-bounded subrings and a pseudo-uniformizer at the first level. [Plus.lean](Plus.lean) identifies the spectrum of the completion with the inverse limit for arbitrary compatible plus rings and descends each rational open. For frames the plus rings at finite levels are the integral closures of the chosen base plus ring. [Adic.lean](Adic.lean) works directly with the full subcategory of adic spaces over the base arising from finite étale algebras. It proves a topological group isomorphism on monodromy and the frame and trace results starting with this group's representations. The comparison with all locally defined analytic covers and arbitrary sheaf local systems remains.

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
