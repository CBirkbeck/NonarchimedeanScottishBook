# Perfectoid rings and the Nonarchimedean Scottish Book

This Lean 4 project uses [Tau Ceti](https://github.com/TauCetiProject/TauCeti) and Mathlib. Problem numbers refer to [Kedlaya’s list](https://scripts.mit.edu/~kedlaya/wiki/index.php?title=The_Nonarchimedean_Scottish_Book). The [research notes](notes/ScottishBookNotes.pdf) give the mathematics. The theorem statements linked below specify exactly what is verified.

**Open problems under investigation.** For Problem 25 the [boundary argument](notes/Problem25Boundary.md) gives a proposed criterion for every strict affinoid, including singular ones. The [formal-model and curve arguments](notes/Problem25Models.md) go beyond affinoids. The other new work concerns [a separation between two quotients in 16](notes/review/Problem16Advance.md), [nonsplit descent in 20](notes/review/Problem20Descent.md) and [the proposed nonnoetherian stalk in 30](notes/review/Problem30Advance.md). The [progress table](notes/Progress.md) distinguishes proved Lean statements from remaining geometric and analytic steps.

**Problems 1, 23 and 36.** The [five-page proof](notes/Problems1-23-36.pdf) covers the uniform Banach field theorem and endomorphisms of the completed algebraic closure of $\mathbf F_p((t))$. The [question file](LocalPerfectoid/FieldQuestions.lean) states the comparison targets before the solutions are imported. The [statement review](STATEMENTS.md) records the conventions and remaining limitations for these and the earlier entries.

**Problem 2 has uniform counterexamples both in characteristic $p$ and over $\mathbf C_p$.** The source is a complete Hausdorff uniform Tate domain with nonempty adic spectrum. Its rational cover is indexed by eight opens. Every completed rational localisation in that cover is perfectoid, for every pair of definition. On each nonempty member, Lean constructs an isomorphism of pre-adic spaces to a sheafy affinoid perfectoid model. The source fails to be perfectoid at any prime.

Both presentations fail the sheaf condition and stable uniformity. [SCOPE.md](SCOPE.md) explains the convention on a perfectoid rational cover of a nonsheafy presentation. The comparison with the functor obtained by sheafification is given in prose. The positive descent result for sheafy or stably uniform presentations is proved in characteristic $p$. The corresponding mixed-characteristic question with those extra assumptions remains unresolved here.

**Problem 32 has an affirmative answer.** For any perfectoid ring $A$ over a perfectoid field $K$ and any Tate affinoid $K$-algebra $B$, the completed tensor product $A\widehat\otimes_K B$ is sheafy. See the [six-page proof](notes/Problem32.pdf) and the [Lean statements](LocalPerfectoid/IndMain32.lean).

## Theorems

| Problem | Lean entry point | Conclusion |
| --- | --- | --- |
| 1 | [`problem1`](LocalPerfectoid/UniformMain.lean), [`answer1`](LocalPerfectoid/UniformStatements.lean), [`problem1_huber`](LocalPerfectoid/UniformHuber.lean) | A uniform Banach field has a complete multiplicative nonarchimedean norm inducing the given topology. Both formulations of uniformity are covered. [Proof](notes/Problem1.md). |
| 2 | [`solution`](LocalPerfectoid/Solution.lean), [`uniform_counterexample`](LocalPerfectoid/ScottishBook.lean) | Uniform counterexamples at every prime in equal characteristic. See the [construction](PROOF.md) and [failure of sheafiness](LocalPerfectoid/Descent.lean). |
| 2 | [`problem2_mixed_obstruction`](LocalPerfectoid/MixedGluing.lean), [`problem2_mixed`](LocalPerfectoid/MixedResults.lean) | Uniform counterexamples over every $\mathbf C_p$. [Rational stability](LocalPerfectoid/PerfectoidStable.lean) is proved for arbitrary perfectoid Tate rings. See the [proof](notes/MixedGluingLean.md). |
| 2 | [`problem2_sheafy` and `problem2_stably_uniform`](LocalPerfectoid/StableDescent.lean) | In characteristic $p$, the unique local roots glue on a sheafy presentation. |
| 3 | [`problem3`](LocalPerfectoid/InvariantFixed.lean) | For a complete Hausdorff perfectoid Tate ring, the fixed ring of a continuous finite group action is perfectoid. [Orbit coefficients](LocalPerfectoid/InvariantRoots.lean) treat groups of order divisible by $p$. |
| 4 | [`problem4_three`](LocalPerfectoid/FibreStableOpen.lean) | There exists a nonperfectoid stably uniform sheafy Tate domain with a proper dense principal Zariski open covered by perfectoid affinoids. |
| 5 | [`problem5` and `complete_example`](LocalPerfectoid/FiveMain.lean) | Stable uniformity can fail after extension by Witt vectors and $p$-adic completion, for every prime. Both inputs are complete Hausdorff. [Proof](notes/Problem5.pdf). |
| 6 | [`problem6_and_21_three`](LocalPerfectoid/FibreStableResults.lean) | There exists a stably uniform Tate domain which is not sousperfectoid. Even a scalar-compatible retraction without additivity or continuity is impossible. |
| 7 | [Birkbeck–Torzewski](Problem7/README.md) | Two uniform strongly sheafy domains fail stable uniformity. The second offending chart is still a domain. The [pinned Lean project](Problem7/upstream) has a separate toolchain and verification procedure. |
| 8 | [`problem8_sheafy` and `problem8_stablyUniform`](LocalPerfectoid/OtherProblem8.lean) | Independence from the ring of integral elements for general Huber rings, including comparison of rational sections across presentations. |
| 9 | [`problem9` and `problem9_complete`](LocalPerfectoid/NineMain.lean) | A finite étale map of complete Hausdorff Huber pairs with full plus rings has stably uniform source and non-stably-uniform target. [Three-page proof](notes/Problem9.pdf). |
| 10 | [`problem10_pair`](LocalPerfectoid/OtherProblem10.lean) | A complete Huber domain with a nonempty analytic adic spectrum and no topologically nilpotent unit. |
| 11 | [`ScottishEleven.problem11`](LocalPerfectoid/ElevenMain.lean) | A separated open immersion in a closed bidisc fails after scalar extension. Formalised using Laurent atlases and the classical affinoid test. [Proof and conventions](notes/Problem11.pdf). |
| 12 | [`problem12_spa` and `problem12_cont`](LocalPerfectoid/InvariantSpectra.lean) | Restriction identifies both valuation orbit spaces with the corresponding spectra of invariants as topological spaces. Uses Tau Ceti's version of Hansen's quotient theorem. |
| 14 | [`converse_false` and `problem14`](LocalPerfectoid/Fourteen.lean) | The algebraic closure of $\mathbf Q_p$ has perfectoid completion and fails the APF condition at depth zero. [Proof](notes/Problem14.md). |
| 15 | [`problem15_rank_one`](LocalPerfectoid/Fifteen.lean), [`problem15_exists`](LocalPerfectoid/FifteenExample.lean) | A perfect nonfield valuation ring with a real-valued valuation missing a positive value has noncoherent Witt ring. Concrete counterexamples for every prime. [Proof](notes/Problem15.md). |
| 16, topology | [`kernel_obstruction`](LocalPerfectoid/SixteenMain.lean), [`tests_iff_finiteRows` and `Family.no_least`](LocalPerfectoid/SixteenAdvance.lean) | Compact tests detect finite sets of rows. The relevant [profinite kernels](notes/review/Problem16Kernels.md) have countable refinements and no least element. The [diamond interpretation](notes/review/Problem16.md) is still in prose. |
| 16, quotient criteria | [Support ideals](LocalPerfectoid/SixteenNext.lean), [proper descent and the boundary criterion](LocalPerfectoid/SixteenNextDescent.lean) | The topological tests for the two quotients can differ. They agree for countably generated gluing ideals. The [example with categorical quotient but no diamond sheaf quotient](notes/review/Problem16Advance.md) uses a free ultrafilter. Its geometric interpretation is in prose. |
| 17 | [Strongly noetherian](LocalPerfectoid/OtherNoetherian.lean) and [perfectoid](LocalPerfectoid/OtherPerfectoid.lean) | A maximal ideal on a completed rational chart can contract to the nonmaximal zero ideal in each class. |
| 18, tower test | [`perfectoid_iff_spectral`](LocalPerfectoid/EighteenTower.lean) | An exact criterion using only traces on explicit finite étale covers at finite levels of a spectral tower. [Proof and interpretation for local systems](notes/Problem18.md). |
| 19, Laurent covers | [`laurent_surjective`](LocalPerfectoid/NineteenLaurent.lean) | The difference of the restriction maps to a Laurent overlap is surjective for any Huber ring. [Proof and scope](notes/Problem19.md). |
| 20, characteristic $p$ | [`problem20_charP`](LocalPerfectoid/TwentyMain.lean) | Every integral Swan-seminormal algebra over a characteristic-$p$ perfectoid Tate ring has perfectoid uniform completion. [Proof](notes/Problem20CharP.md). |
| 20, both characteristics | [`perfectoid_of_aic`](LocalPerfectoid/TwentyImproved.lean), [`perfectoid_split_principal`](LocalPerfectoid/TwentyPolynomial.lean) | Uniform completion of an integral Swan-seminormal extension of an [absolutely integrally closed](notes/review/Problem20Improved.md) perfectoid Tate ring is perfectoid. More generally there are [split equation](notes/review/Problem20Split.md) and [ideal conditions](notes/review/Problem20Lattice.md). |
| 20, descent | [Conductor](LocalPerfectoid/TwentyDescentSwan.lean), [coefficients](LocalPerfectoid/TwentyDescentCoefficient.lean), [evaluation](LocalPerfectoid/TwentyDescentCover.lean), [invariants](LocalPerfectoid/TwentyDescent.lean) | [Descent for nonsplit equations](notes/review/Problem20Descent.md) with arbitrary finite groups. The construction of the splitting data and one-equation approximation in general remain open formal obligations. |
| 21 | [Field test](LocalPerfectoid/FibreStableResults.lean), [`problem21_ring` and `problem21_space`](LocalPerfectoid/ResidueCriterion.lean) | All completed residue fields can be perfectoid on a stably uniform nonperfectoid domain. In characteristic $p$, simultaneous approximation of their roots at one fixed precision gives an exact criterion for complete uniform Tate rings, and for the space when sheafy. |
| 21, finite étale tower | [`problem21_etale` and `problem21_etale_exists`](LocalPerfectoid/TwentyOneMain.lean) | Over every perfectoid field of characteristic $p$, the proposed ring implication fails for a completed tower of finite free étale affinoids with full plus rings. [Statement](LocalPerfectoid/TwentyOneQuestion.lean) and [proof](notes/Problem21.md). The presentation-limit pre-adic space admits no perfectoid atlas. Sheafiness of the limit is a separate question. |
| 22 | [`problem22`](LocalPerfectoid/FinitePreservation.lean) | A continuous map of perfectoid Tate rings at a common prime is module finite iff its tilt is module finite. See the [direct proof](notes/Problem22Lean.md). |
| 23 | [`problem23` and `problem23_endomorphism`](LocalPerfectoid/TameMain.lean) | For every prime an isometric automorphism sends $t$ to an element transcendental over the completed maximal tame field. [Proof](notes/Problems23and36.md). |
| 24 and 28 | [`problem28`](LocalPerfectoid/Problem28.lean), [`problem28_stable_Cp`](LocalPerfectoid/MixedSpace.lean) | Multiplication by a nonzero element of a perfectoid Tate domain is an isometry with closed image. The element dies on a nonempty rational open. The completed rational localisation is nonzero and nonflat. The examples exist in every prime characteristic and over each $\mathbf C_p$. |
| 25, polydiscs | [`problem25_polydisc`](LocalPerfectoid/TwentyFiveMain.lean), [`problem25_affinoid`](LocalPerfectoid/TwentyFiveAffinoid.lean) | For a finite flat endomorphism of the closed unit $d$-polydisc, the canonical completion is perfectoid iff the entire Jacobian of the $d$-th iterate of the reduction vanishes. The same test characterises affinoid perfectoid limits with global density. [Proof and scope](notes/Problem25.md). |
| 25, boundary fields | [Gauss field](LocalPerfectoid/TwentyFivePoint.lean), [normal](LocalPerfectoid/TwentyFiveNormal.lean), [singular](LocalPerfectoid/TwentyFiveSingular.lean) and [reducible fibres](LocalPerfectoid/TwentyFiveComponents.lean) | On polydiscs the ordinary residue field of the stationary Gauss path detects perfectoidness. More generally the [function-field criterion](notes/Problem25Boundary.md) is checked under explicit presentation and normalization hypotheses. The [conductor obstruction](LocalPerfectoid/TwentyFiveConductor.lean) is the algebraic core of the [singular curve argument](notes/Problem25Models.md). |
| 26 | [`question26` and `exists_quasicoherent`](LocalPerfectoid/TwentySixMain.lean) | A quasicompact perfectoid space is nonaffinoid although every quasi-coherent analytic module is flasque, with vanishing positive cohomology on every open. [Proof](notes/Problem26.pdf). |
| 30, obstruction | [Stalk criterion](LocalPerfectoid/ThirtyDual.lean), [coordinates](LocalPerfectoid/ThirtyConstruction.lean), [patching](LocalPerfectoid/ThirtyFlat.lean) | Lean proves the nonnoetherian stalk criterion and [several steps](notes/review/Problem30Patching.md) toward the proposed [ordinary annulus](notes/review/Problem30Ordinary.md). The strongly noetherian example remains to be constructed. |
| 30, gluing | [Direct gluing](LocalPerfectoid/ThirtyNext.lean), [difference map](LocalPerfectoid/ThirtyNextDifference.lean), [outer chart](LocalPerfectoid/ThirtyNextChart.lean) | Noetherianity modulo one element can be glued without flatness. The [proposed stalk calculation](notes/review/Problem30Advance.md) is in prose. |
| 32 | [`problem32` and `problem32_quotient`](LocalPerfectoid/IndMain32.lean) | Sheafiness for arbitrary affinoid coefficients, including nonreduced and singular algebras. |
| 34 | [`problem34_three`](LocalPerfectoid/AdicFibreResults.lean), [`problem34_nonfinite_three` and `problem34_finite`](LocalPerfectoid/FiniteAdicFibres.lean) | An affinoid perfectoid base and perfectoid completed fibres do not suffice, even with a stably uniform affinoid total space. The morphism is not finite. The completed fibre criterion holds for finite maps in characteristic $p$ under the stated uniformity assumptions. |
| 35 | [`problem35`](LocalPerfectoid/Problem35.lean) | A complete Hausdorff uniform Tate pair admits no map to a stably uniform pair inducing a bijection on spectra and isomorphisms of completed residue fields. [Proof by glued discs](notes/Problem35Lean.md). |
| 36 | [`answers23_36` and `problem36_topological`](LocalPerfectoid/TameStatements.lean), [`problem36_criterion`](LocalPerfectoid/TameMain.lean) | Algebraicity over the completed tame field is sufficient for continuous endomorphisms and unnecessary even for isometric automorphisms. Without continuity it is insufficient, and no criterion depending only on the parameter image can work. |
| 37 | [`answer37` and `problem37`](LocalPerfectoid/ThirtySeven.lean) | There is a complete strongly noetherian Tate ring whose underlying ring is a field, hence excellent, but whose one-variable Tate algebra fails the G-ring condition. [Proof](notes/Problem37.pdf). |
| 39, algebra | [`level_one_equations` and `finite_refinement_iff`](LocalPerfectoid/ThirtyNine.lean) | Denominator reduction and finite refinement under the specified module hypotheses. The [comparison with integral cohomology](notes/review/Problem39Denominators.md) remains to be formalised. |
| 40 | [`Tower.problem40_three`](LocalPerfectoid/AdicTowerResults.lean) | The identity tower on the example for 34 has perfectoid tilde-limits on every fibre and no perfectoid tilde-limit globally. The proof checks both topology and [density from the ring colimit](LocalPerfectoid/AdicTowerRingImage.lean). |

The earlier examples for 4, 6, 21, 34 and 40 work for every odd prime. For 34 and 40 the fibre means a categorical pullback in adic spaces along the spectrum of the completed residue field with the valuation ring at the given point, including higher ranks. Under this convention 34 contradicts the proposer’s affinoid comment as written. See the [fibre and tower argument](notes/AdicFibresLean.md). The identity tower addresses the general question in 40. The motivating abelian-variety example has additional structure.

## Arguments for review

For Problem 39 see the proposed [intrinsic ring criterion](notes/review/Problem39.md) and the [finite-module refinement](notes/review/Problem39Modules.md). The comparison with cohomology of algebraic blowups is a mathematical argument for review.

The proposed [diamond quotient criteria and obstruction for 16](notes/review/Problem16.md) and [uniform completion proof for 20](notes/review/Problem20.md) go beyond the Lean results in the table. In 20 the extension to general perfectoid Tate rings uses a quantitative Fourier approximation and almost purity. The [collision approximation](LocalPerfectoid/TwentyCollision.lean) proves Lemma 5 given the ideal properties from Proposition 3 and Lemma 4. The question explicitly allows uniform completion. The argument leaves ordinary completion in a separately prescribed topology open.

The [proof for Problem 11](notes/Problem11Lean.md) follows the formalisation. The [original drafts](notes/review/Problems9-11-review.pdf) use different models. The characteristic-two draft for 9 and the [analytic variant](notes/review/Problem9Analytic.md) are informal arguments. The verified negative answer to 9 uses complexification of a square-zero extension. See the [proof](notes/Problem9Lean.md) and the [independent formulation](LocalPerfectoid/NineQuestion.lean).

## Problem 32

The main theorem [`LocalPerfectoid.ScottishBook.problem32`](LocalPerfectoid/IndMain32.lean) takes a continuous structure map $K\to A$. It uses Tau Ceti's `IsPerfectoidField` and `IsPerfectoidTateRing` at the same prime and requires no choice of norm on $A$. The conclusion `IsSheafyRing (CompletedTensor K A B)` quantifies over all rings of integral elements. Both characteristics are covered. The Lean statements use `Type 0`.

Here $T_n=K\langle X_1,\ldots,X_n\rangle$ has unit polyradius. The intrinsic statement assumes `IsAffinoidAlgebra K B` on the complete ultrametric normed $K$-algebra $B$. This means there exists a surjective algebra map $T_n\to B$. The open quotient property follows in Lean. The theorem `problem32_presentation` accepts an open quotient presentation of a topological algebra directly. In `problem32_quotient` the input is just $n$ and **any ideal** $J\subseteq T_n$ in addition to $K,A$ and the perfectoid hypotheses. Arbitrary real polyradii are outside this convention.

The final statement check [`Problem32Check.structureSheaf`](Audit.lean) starts directly from an ideal of the Tate algebra. Its conclusion is the category-theoretic sheaf condition `Presheaf.IsSheaf` for the structure presheaf on the adic spectrum, for every ring of integral elements and every compatible pair of definition. It also prints the transitive axioms of this formulation.

1. [`problem32_charts`](LocalPerfectoid/IndMain32.lean) proves flatness over $T_n$ and closedness of every extended coefficient ideal on every iterated rational chart of $A\widehat\otimes_K T_n$. The [induction](LocalPerfectoid/IndIdeals32.lean) uses [prime reduction](LocalPerfectoid/Desc32Oka.lean), [Weierstrass division](LocalPerfectoid/IndWeier32.lean) and a [finite module presentation](LocalPerfectoid/IndAlg32.lean).
2. The key [closed embedding](LocalPerfectoid/IndRegular32.lean) comes from [small translations](LocalPerfectoid/IndAct32.lean), [Laurent covers](LocalPerfectoid/IndLaur32.lean) and [finite differences](LocalPerfectoid/IndDiff32.lean) on a possibly nonuniform quotient. Strictly increasing scalar norms keep every nonempty sum of shifts in an annulus on which the translated polynomial is a unit.
3. [Quotient descent](LocalPerfectoid/Desc32Transfer.lean) gives Laurent gluing downstairs. The proof never assumes that $B$ is reduced, seminormal or a complete intersection.

The [proof guide](notes/TensorLean.md) also lists the earlier special cases. The [alternative induction](notes/Problem32Induction.md) uses an auxiliary power series variable. The six-page proof follows the checked scalar argument.

## Problem 7

The two counterexamples of Christopher Birkbeck and Alex Torzewski are included as a git submodule. Use [the separate instructions](Problem7/README.md) for its pin and proof checks. The main build does not require the submodule. The authors report successful Comparator checks at the pinned revision. The independent integration audit has not been run against their Lean 4.33.0 build here.

## Inspect the statements

```lean
import LocalPerfectoid
open LocalPerfectoid.ScottishBook
#print LocalPerfectoid.Statement
#print MixedObstructionOver
#print NoStableReplacement
#print NonfiniteFibreCounterexample
#print Tower.IdentityTowerCounterexample
#print ScottishBookQuestions.Question1
#print ScottishBookQuestions.IsCompletedTame
#print ScottishBookQuestions.Question23
#check answer1
#check answers23_36
#check problem36_criterion
#check problem3
#check problem12_cont
#check LocalPerfectoid.NonTate.problem10_pair
#check ScottishFourteen.converse_false
#check ScottishFifteen.problem15_exists
#check ScottishTwenty.Split.perfectoid_of_aic
#check problem21_etale_exists
#check ScottishTwentyFive.Disc.problem25_affinoid
#check ScottishTwentyFive.Disc.problem25_point
#check ScottishTwentyFive.Disc.problem25_residue
#check ScottishTwentyFive.Components.perfectoid_iff
#check ScottishTwentyFive.conductor_obstruction
#check ScottishSixteen.Support.strict_separation
#check ScottishTwenty.Descent.presentation_of_cover
#check ScottishThirty.Patching.noetherian_modulo_cut
#check problem21_space
#check problem22
#check problem32
#check problem32_quotient
#check problem32_presentation
#check problem32_charts
#print axioms problem32
#check problem32_thickened_polydisc
#check problem32_finite
#check problem32_all_finite
#check problem32_one_variable
#check problem32_hypersurface
#check problem34_finite
#print axioms problem2_mixed_obstruction
#print axioms problem35
```

## Reproduce the build

Use Git, Python 3, and Lean via elan. Run these commands in the extracted project directory.

```bash
bash prepare.sh
bash verify.sh
```

The optional first command fetches the pinned dependencies with shallow Git history and requests only the relevant Mathlib cache entries. An initial installation needs network access and several GB of disk space. If the cache is unavailable, Lake can build the missing modules from source. For an existing checkout with dependencies available, the verification commands are simply

```bash
lake build LocalPerfectoid
lake env lean Audit.lean
```

The project does not require modifying a Tau Ceti checkout. The manifest pins all dependencies. Avoid updating the pins if you want to reproduce these results.

| Component | Revision |
| --- | --- |
| Lean | `leanprover/lean4:v4.37.0-rc2` |
| [Tau Ceti](https://github.com/TauCetiProject/TauCeti/tree/f2e4a00f16f2b6a94d1826ce71989c0f62a7f8a5) | `f2e4a00f16f2b6a94d1826ce71989c0f62a7f8a5` |
| [Mathlib](https://github.com/leanprover-community/mathlib4/tree/a7bad5ae42e320dcf36ebf887120108d5239c727) | `a7bad5ae42e320dcf36ebf887120108d5239c727` |

## Proof checks

The [latest build and axiom audit](open-problems-verification.log) checked all 419 modules in the main project. There are 6,574 declarations, of which 4,919 are theorem declarations including generated ones. The [audit](Audit.lean) checks all project declarations by originating module and includes statement checks for selected theorems. It rejects project axioms and transitive dependencies outside `propext`, `Classical.choice` and `Quot.sound`. Problem 7 has [its own check](Problem7/README.md).

Run the following command after building. It uses one temporary export file at a time.

```bash
bash replay.sh
```

The replay uses seventeen separate exports. The first fifteen rows record earlier checks at the revisions when those groups were added. The final two rows cover selected roots in this update. Nanoda verifies the dependency closures under the same three-axiom policy. The counts overlap. The last column records the result from `leanchecker-paranoid --from-export`.

| Configuration | Selected roots | Nanoda declarations | Lean kernel |
| --- | ---: | ---: | --- |
| [Main](nanoda.json) | 132 | [82,493](nanoda.log) | [Accepted](paranoid.log) |
| [Supplement](supplement.json) | 9 | [70,115](supplement-nanoda.log) | [Accepted](supplement-paranoid.log) |
| [Problem 32](problem32.json) | 8 | [68,996](problem32-nanoda.log) | [Accepted](problem32-paranoid.log) |
| [Problems 23 and 36](tame.json) | 12 | [45,737](tame-nanoda.log) | [Accepted](tame-paranoid.log) |
| [Problem 1](uniform.json) | 5 | [20,255](uniform-nanoda.log) | [Accepted](uniform-paranoid.log) |
| [Problem 9](problem9.json) | 3 | [63,545](problem9-nanoda.log) | [Accepted](problem9-paranoid.log) |
| [Problem 11](problem11.json) | 4 | [55,423](problem11-nanoda.log) | [Accepted](problem11-paranoid.log) |
| [Problem 26](problem26.json) | 4 | [83,599](problem26-nanoda.log) | [Accepted](problem26-paranoid.log) |
| [Problem 5](problem5.json) | 4 | [71,989](problem5-nanoda.log) | [Accepted](problem5-paranoid.log) |
| [Problem 37](problem37.json) | 5 | [69,935](problem37-nanoda.log) | [Accepted](problem37-paranoid.log) |
| [Parts of 16 and 20](parts16-20.json) | 8 | [29,509](parts16-20-nanoda.log) | [Accepted](parts16-20-paranoid.log) |
| [Trace tests and stalks](traces-stalks.json) | 5 | [59,892](traces-stalks-nanoda.log) | [Accepted](traces-stalks-paranoid.log) |
| [Tower and collision lemmas](intrinsic18.json) | 3 | [33,351](intrinsic18-nanoda.log) | [Accepted](intrinsic18-paranoid.log) |
| [Towers, completion and related results](towers.json) | 45 | [77,393](towers-nanoda.log) | [Accepted](towers-paranoid.log) |
| [APF extensions and Witt rings](fields-witt.json) | 11 | [73,269](fields-witt-nanoda.log) | [Accepted](fields-witt-paranoid.log) |
| [Problems 16, 20, 25 and 30](open-problems.json) | 63 | [70,888](open-problems-nanoda.log) | [Accepted](open-problems-paranoid.log) |
| [Component fields and the conductor](components.json) | 5 | [29,696](components-nanoda.log) | [Accepted](components-paranoid.log) |

The byte counts and digests identify the exports used for these logs. Declaration order can change between exports.

| Temporary export | Bytes | SHA-256 |
| --- | ---: | --- |
| Main | 836,406,228 | `72b31edbdc8954c5b2b5f579e47847eeaaa9d04de168c662060e549be1adadc5` |
| Supplement | 641,264,958 | `3bc6cefcdea9969504e9c6785740dd05d2a658088f319f63e881fb477ed600a3` |
| Problem 32 | 642,041,855 | `05b84c94b637b4c72e70a0145dc745477bce1561caf845c401dbe5ad7a7f9f0a` |
| Problems 23 and 36 | 287,912,553 | `2a3dbaded80a6b11612aff516a987b3aa7c5d39d183f809d485abfbde4175483` |
| Problem 1 | 91,764,806 | `e8188f02894ca677d1d2ee0145fb833855d3dc0ceca403a9e984549efc28d8ea` |
| Problem 9 | 560,614,987 | `e272e1a443e516115feaf430aaf2404711ee9b48344155d09d449ee279973f96` |
| Problem 11 | 422,558,858 | `c2e32cf8e4fd537053e0a4f0a247e0beb2c82e0b501a922fa9c45c1813e2b5a9` |
| Problem 26 | 778,992,478 | `3b146790681d1a4f919d1de77f3d413f905d56a197137b4792a84fb42cdd218c` |
| Problem 5 | 634,204,978 | `db6e361602cce389f8eeabaaf420ac3eb41b0ba4d1b45587af61f28787c25fa5` |
| Problem 37 | 607,444,725 | `1fdc6ac7771450838efc998c62336e58bf904d84d721ca3568a7904d6c3069cd` |
| Parts of 16 and 20 | 173,683,888 | `b9eef5f3bbfd43e8ad2ab1f58dfe0016b05fa14a78ca8e9c7d280e7987b85768` |
| Trace tests and stalks | 513,415,096 | `3d2c703acd895409d08ad858e4a90620b36a712f0b69447eecc721667d86c7cd` |
| Tower and collision lemmas | 197,329,799 | `e6f5aa7b01d77dbda9ca966c997da44eb08e4f820bec2b254dbbfc255af4765b` |
| Towers, completion and related results | 733,654,382 | `90c373a687faace9cc2377089afa4236c000a9195b8eca277ea81ffb30663264` |
| APF extensions and Witt rings | 591,202,081 | `5b8f5c8e23242c2c98b04a4e97ff5bb1f6f94b13948bc4f480624d309ba59353` |
| Problems 16, 20, 25 and 30 | 645,021,326 | `b528996e6d9d8d9e85d154f3ce702e6f51f857eeb751ba4fad1ea46c4cb58d38` |
| Component fields and the conductor | 175,570,645 | `0816f0bbfa3def610c6a7e199f06d0a222cc243b25b1f39f32e4b9e64a961170` |

[SHA256SUMS](SHA256SUMS) covers all tracked regular files except itself. The Problem 7 submodule is pinned by its Git commit and [REVISION](Problem7/REVISION). The [audit script](Problem7/audit.sh) compares these identifiers with the checked-out submodule.

The adapted portions of Tau Ceti’s Laurent gluing proofs in [NilSheafyExact.lean](LocalPerfectoid/NilSheafyExact.lean), [NilSheafyTransfer.lean](LocalPerfectoid/NilSheafyTransfer.lean) and [NineteenLaurent.lean](LocalPerfectoid/NineteenLaurent.lean) retain their original notices. See [LICENSE-TauCeti](LICENSE-TauCeti).
