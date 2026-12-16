# Perfectoid rings and the Nonarchimedean Scottish Book

This Lean 4 project uses [Tau Ceti](https://github.com/TauCetiProject/TauCeti) and Mathlib. Problem numbers refer to [Kedlaya’s list](https://scripts.mit.edu/~kedlaya/wiki/index.php?title=The_Nonarchimedean_Scottish_Book). The [research notes](notes/ScottishBookNotes.pdf) give the mathematics. The theorem statements linked below specify exactly what is verified.

Start with the [index of all forty questions](LocalPerfectoid/Questions/README.md) to find each challenge, solution and supporting code. The new [Paper Forge research paper](paper/README.md) gives a concise account of the sixteen-question result catalogue, with shared methods, precise statements, earlier work and proofs or proof sketches. Read the [online Paper Forge edition](https://cbirkbeck.github.io/NonarchimedeanScottishBook/). Its editable source is [the LaTeX manuscript](paper/inputs/draft/main.tex); the same source builds the interactive edition and PDFs.

**Problems 1, 23 and 36.** The [five-page proof](notes/Problems1-23-36.pdf) covers the uniform Banach field theorem and endomorphisms of the completed algebraic closure of $\mathbf F_p((t))$. The [question file](LocalPerfectoid/Shared/FieldQuestions.lean) states the comparison targets before the solutions are imported. The [statement review](STATEMENTS.md) records the conventions and remaining limitations for these and the earlier entries.

**Problem 2 has a Lean-checked negative answer even for stably uniform, sheafy presentations.** For every prime, [negative_answer](LocalPerfectoid/Questions/Q02/PerfectoidSpace.lean) gives a complete Tate domain over $\mathbf C_p$ with two perfectoid rational charts and nonperfectoid global sections. The [Lean proof guide](notes/Problem2Lean.md) explains the direct Frobenius obstruction. The separate [six-page argument](notes/Problem2Sheafy.pdf) studies the optimal splitting constant $p^{p/(p-1)}$ in prose.

**The two earlier Lean counterexamples to Problem 2 are uniform.** The source is a complete Hausdorff uniform Tate domain with nonempty adic spectrum. Its rational cover is indexed by eight opens. Every completed rational localisation in that cover is perfectoid, for every pair of definition. On each nonempty member, Lean constructs an isomorphism of pre-adic spaces to a sheafy affinoid perfectoid model. The source fails to be perfectoid at any prime.

Both presentations fail the sheaf condition and stable uniformity. [SCOPE.md](SCOPE.md) explains the convention on a perfectoid rational cover of a nonsheafy presentation. The comparison with the functor obtained by sheafification is given in prose. The positive descent result for sheafy or stably uniform presentations is proved in characteristic $p$. The new mixed-characteristic construction above uses a different ring.

**Problem 32 has an affirmative answer at arbitrary positive real radii.** For a complete Hausdorff perfectoid Tate algebra $A$ over a perfectoid field $K$ and a Banach quotient $B$ of a finite polydisc, $A\widehat\otimes_K B$ is sheafy. The [Lean theorem](LocalPerfectoid/Questions/Q32/AnyRadius.lean) and [proof guide](notes/Problem32Radii.md) extend the [strict affinoid proof](notes/Problem32.pdf).

## Browse by question

The [question index](LocalPerfectoid/Questions/README.md) covers **all forty questions**. Thirty-one folders have implemented results, including [criteria for 16, 18 and 25 and partial results for 20](notes/SevenQuestions.md). The remaining nine have status READMEs only. Question-specific code lives under `LocalPerfectoid/Questions/QNN/`, with shared dependencies under `LocalPerfectoid/Shared/`. Every implemented question has visible [challenge and solution entry points](LocalPerfectoid/Questions/README.md). Question 7 preserves the independent upstream project and toolchain.

The [reorganization guide](REORGANIZATION.md) explains the explicit statement targets, build coverage and source-preservation check. Historical theorem names are unchanged. The [statement review](STATEMENTS.md) records the scope qualifications that distinguish new results, prior known answers and partial progress.

## Theorems

[Six research notes for review](notes/Extensions.pdf) · [PDF build script](scripts/build_extensions.py)

The Lean column links to formal statements. The additional mathematical arguments for [2](notes/Problem2Sheafy.md), [9](notes/Problem9Tate.md), [11](notes/Problem11Lean.md), [30](notes/Problem30Stalk.md) and [36](notes/Problem36Parameters.md) are proofs for review. They go beyond the formal statements and the published catalogue.

| Problem | Lean entry point | Conclusion |
| --- | --- | --- |
| 1 | [`problem1`](LocalPerfectoid/Questions/Q01/UniformMain.lean), [`answer1`](LocalPerfectoid/Questions/Q01/UniformStatements.lean), [`problem1_huber`](LocalPerfectoid/Questions/Q01/UniformHuber.lean) | A uniform Banach field has a complete multiplicative nonarchimedean norm inducing the given topology. Both formulations of uniformity are covered. [Proof](notes/Problem1.md). |
| 2 | [`solution`](LocalPerfectoid/Shared/Solution.lean), [`uniform_counterexample`](LocalPerfectoid/Shared/ScottishBook.lean) | Nonsheafy uniform counterexamples at every prime in equal characteristic. See the [construction](PROOF.md) and [failure of sheafiness](LocalPerfectoid/Shared/Descent.lean). |
| 2 | [`problem2_mixed_obstruction`](LocalPerfectoid/Questions/Q02/MixedGluing.lean), [`problem2_mixed`](LocalPerfectoid/Shared/MixedResults.lean) | Nonsheafy uniform counterexamples over every $\mathbf C_p$. [Rational stability](LocalPerfectoid/Shared/PerfectoidStable.lean) is proved for arbitrary perfectoid Tate rings. See the [proof](notes/MixedGluingLean.md). |
| 2 | [`problem2_sheafy` and `problem2_stably_uniform`](LocalPerfectoid/Shared/StableDescent.lean) | In characteristic $p$, the unique local roots glue on a sheafy presentation. The [two criteria](notes/Problem2Gap.md) give a numerical bound and a closed-image test on the tilt. |
| 2, mixed characteristic | [`negative_answer`](LocalPerfectoid/Questions/Q02/PerfectoidSpace.lean), [`sheafy_over`, `sheafy_Cp`](LocalPerfectoid/Questions/Q02/Sheafy.lean) | For every prime, a complete stably uniform sheafy Tate domain has a perfectoid rational cover by two opens and is nonperfectoid at every prime. [Geometric statement](LocalPerfectoid/Questions/Q02/Geometric.lean) · [Stable uniformity from an exact perfectoid square](LocalPerfectoid/Questions/Q02/StableSquare.lean) · [Proof guide](notes/Problem2Lean.md). |
| 3 | [`problem3`](LocalPerfectoid/Questions/Q03/InvariantFixed.lean) | For a complete Hausdorff perfectoid Tate ring, the fixed ring of a continuous finite group action is perfectoid. [Orbit coefficients](LocalPerfectoid/Questions/Q03/InvariantRoots.lean) treat groups of order divisible by $p$. |
| 4 | [`problem4_three`](LocalPerfectoid/Questions/Q04/FibreStableOpen.lean) | There exists a nonperfectoid stably uniform sheafy Tate domain with a proper dense principal Zariski open covered by perfectoid affinoids. |
| 5 | [`problem5` and `complete_example`](LocalPerfectoid/Questions/Q05/FiveMain.lean) | Stable uniformity can fail after extension by Witt vectors and $p$-adic completion, for every prime. Both inputs are complete Hausdorff. [Proof](notes/Problem5.pdf). |
| 6 | [`problem6_and_21_three`](LocalPerfectoid/Shared/FibreStableResults.lean) | There exists a stably uniform Tate domain which is not sousperfectoid. Even a scalar-compatible retraction without additivity or continuity is impossible. |
| 7 | [Birkbeck–Torzewski](LocalPerfectoid/Questions/Q07/README.md) | Two uniform strongly sheafy domains fail stable uniformity. The second offending chart is still a domain. The [pinned Lean project](LocalPerfectoid/Questions/Q07/upstream) has a separate toolchain and verification procedure. |
| 8 | [`problem8_sheafy` and `problem8_stablyUniform`](LocalPerfectoid/Shared/OtherProblem8.lean) | Independence from the ring of integral elements for general Huber rings, including comparison of rational sections across presentations. |
| 9 | [General counterexample](LocalPerfectoid/Questions/Q09/NineMain.lean) · [Tate theorem](LocalPerfectoid/Questions/Q09/TateAscent.lean) | **No in general, yes for Tate rings.** The counterexample is nonanalytic. Stable uniformity ascends along every finite étale map of Tate Huber pairs and descends under faithful flatness, including for incomplete and nonseparated presentations. The [note](notes/Problem9Tate.md) also treats the general analytic case in prose. |
| 10 | [`problem10_pair`](LocalPerfectoid/Questions/Q10/OtherProblem10.lean) | A complete Huber domain with a nonempty analytic adic spectrum and no topologically nilpotent unit. |
| 11 | [Rigid spaces](LocalPerfectoid/Questions/Q11/RigidExtension.lean) | An open immersion of separated rigid spaces can fail to be open after scalar extension. Lean proves [Tate gluing and the comparison](notes/Problem11Lean.md) with analytic sheaves, the categorical gluing property and the mapping property of scalar extension against all rigid targets. |
| 12 | [`problem12_spa` and `problem12_cont`](LocalPerfectoid/Questions/Q12/InvariantSpectra.lean) | Restriction identifies both valuation orbit spaces with the corresponding spectra of invariants as topological spaces. Uses Tau Ceti's version of Hansen's quotient theorem. |
| 16, topology and [quotient criteria](LocalPerfectoid/Questions/Q16/Quotient.lean) | [`kernel_obstruction`](LocalPerfectoid/Questions/Q16/SixteenMain.lean) | The compactness obstruction in the [proposed diamond counterexample](notes/review/Problem16.md) is verified for all compact covers. The [twisted involution](LocalPerfectoid/Questions/Q16/Twisted.lean) has a [categorical quotient for all adic targets](LocalPerfectoid/Questions/Q16/AdicQuotient.lean). Lean also computes the [ambient v-sheaf quotient](notes/review/Problem16.md#the-ambient-coequalizer-in-lean). The [two diamond criteria](notes/review/Problem16.md#diamond-atlases-and-two-quotient-criteria-in-lean) give an involution with [no coequalizer](LocalPerfectoid/Questions/Q16/Coequalizer.lean) and a second example separating the two criteria. [ProCriterion.lean](LocalPerfectoid/Questions/Q16/ProCriterion.lean) proves the full classification for the same involutions on both sites. [Original.lean](LocalPerfectoid/Questions/Q16/Original.lean) proves that the pro-étale sheaf quotient is a diamond exactly when the support ideal has a greatest element modulo finite sets. [ProSource.lean](LocalPerfectoid/Questions/Q16/ProSource.lean) constructs a pro-étale atlas of the source. [Exact orbit-sheaf and categorical tests](LocalPerfectoid/Questions/Q16/OrbitColimit.lean) for arbitrary actions on both affinoid perfectoid sites. [Joint colimit criteria](LocalPerfectoid/Questions/Q16/GroupCriteria.lean) and a fixed-atlas test for the least invariant kernel. [Both tests on all perfectoid spaces](LocalPerfectoid/Questions/Q16/PerfQuotient.lean) in the effective atlas formulation. |
| 17 | [Strongly noetherian](LocalPerfectoid/Questions/Q17/OtherNoetherian.lean) and [perfectoid](LocalPerfectoid/Questions/Q17/OtherPerfectoid.lean) | A maximal ideal on a completed rational chart can contract to the nonmaximal zero ideal in each class. |
| 18, [canonical limit](LocalPerfectoid/Questions/Q18/Affinoid.lean) | [`perfectoid_iff_spectral`](LocalPerfectoid/Questions/Q18/EighteenTower.lean) | An exact trace criterion on finite levels, including the [analytic frame tower](LocalPerfectoid/Questions/Q18/Huber.lean) of a continuous $\mathbf Z_p$-representation of $\pi_1(\operatorname{Spec} A,x)$ for connected base, and [monodromy of all finite étale adic covers](notes/Problem18Adic.md). [Global affinoid presentation by Laurent descent](notes/Problem18Patching.md). [Construction from sheaves on the finite étale site](LocalPerfectoid/Questions/Q18/System.lean) and [étale sheaves with finite étale trivializations](LocalPerfectoid/Questions/Q18/EtaleSystem.lean). [Effective descent on finite étale tests](LocalPerfectoid/Questions/Q18/AffineLocal.lean). [Ordinary.lean](LocalPerfectoid/Questions/Q18/Ordinary.lean) glues finite étale pairs and their universal sections over ordinary opens. [LiftTest.lean](LocalPerfectoid/Questions/Q18/LiftTest.lean) proves global representability on the full small étale site for arbitrary étale trivializations. [Frames on every small étale test](notes/Problem18Adic.md#frame-functor-on-the-entire-small-étale-site). [Full frames on all analytic étale tests](LocalPerfectoid/Questions/Q18/Arbitrary.lean) with fixed rank and locally surjective transitions, including disconnected bases and arbitrary $p$-torsion. [Sheaf cokernels, epimorphisms and local reduction](LocalPerfectoid/Questions/Q18/QuotientReduction.lean) yield the same tower criterion. [Locally varying ranks and cofinal finite free trivializations](LocalPerfectoid/Questions/Q18/CofinalQuotient.lean). |
| 20, characteristic $p$ and [split equations](LocalPerfectoid/Questions/Q20/Applications.lean) | [`problem20_charP`](LocalPerfectoid/Questions/Q20/TwentyMain.lean) | Every integral Swan-seminormal algebra over a characteristic-$p$ perfectoid Tate ring has perfectoid uniform completion. [Proof](notes/Problem20CharP.md). The [integral approximation theorem](notes/Problem20Integral.md) extends this to elementwise split equations over every perfectoid Tate base, in particular to [absolutely integrally closed bases](LocalPerfectoid/Questions/Q20/TwentyImproved.lean). [SwanLimit.lean](LocalPerfectoid/Questions/Q20/SwanLimit.lean) proves Swan seminormality of the base by estimating the integral difference map on a Laurent cover. [PrimeSplit.lean](LocalPerfectoid/Questions/Q20/PrimeSplit.lean) handles ordinary cyclic splitting algebras of order $p$ when $p$ is invertible. For $p$ invertible this includes [all finite solvable group actions](notes/review/Problem20.md#15-arbitrary-finite-solvable-group-actions) and [arbitrary families of radicals and roots of quartics](notes/review/Problem20.md#17-separate-covers-for-the-generators). The [finite case](LocalPerfectoid/Questions/Q20/FiniteQuestion.lean) is equivalent to the symmetric group case. With $p$ invertible there is a [reduction to Swan seminormality on reduced special fibres](notes/review/Problem20.md#18-reducing-uniform-estimates-to-a-swan-condition-modulo-the-radical-of-p) for the group problem. Allowing arbitrary $p$-torsion, Lean gives an [exact fixed-ideal test modulo $p$ and a pseudo-uniformizer](notes/review/Problem20.md#21-the-fibre-modulo-p-and-an-arbitrary-pseudo-uniformizer), a [reduction to regular permutations](LocalPerfectoid/Questions/Q20/RegularPermutation.lean) and [perfectoid uniform completion for finite projective integral lattices](LocalPerfectoid/Questions/Q20/ProjectiveSwan.lean). Over an integral perfectoid ring or a complete Hausdorff perfectoid Tate ring, a finite algebra is [étale exactly when it is projective and Swan-seminormal](LocalPerfectoid/Questions/Q20/SwanCriterion.lean). A finite projective Swan model over the base lattice suffices for perfectoid uniform completion. [Unscaled approximation and tame cyclic descent](LocalPerfectoid/Questions/Q20/TameAny.lean) including $p$-torsion. [All finite solvable groups](LocalPerfectoid/Questions/Q20/SolvableAny.lean), [families of radicals and equations of degree at most four](LocalPerfectoid/Questions/Q20/RadicalFamily.lean), and [at most four module generators](LocalPerfectoid/Questions/Q20/QuarticAny.lean) at every prime, including arbitrary torsion. [Successive adjunctions](LocalPerfectoid/Questions/Q20/TowerFamily.lean) allow coefficients from all preceding stages. The general question reduces to [simple alternating groups](LocalPerfectoid/Questions/Q20/Doubled.lean) or [trace-zero elements with orbit size prime to p](LocalPerfectoid/Questions/Q20/TraceOrbit.lean). Varying the base, it suffices to test [generically étale prime-degree equations](LocalPerfectoid/Questions/Q20/EtaleTest.lean). Lean also proves the theorem for [separated tame critical sections](LocalPerfectoid/Questions/Q20/CriticalSeparated.lean) by [finite group descent on the coefficient ring](LocalPerfectoid/Questions/Q20/BaseDescent.lean). [The derivative criterion](LocalPerfectoid/Questions/Q20/SeparableDerivative.lean) includes nonsplit critical loci. [Reduction by trace minors](LocalPerfectoid/Questions/Q20/GramTest.lean) leaves a single open and closed gluing problem. [The global construction](LocalPerfectoid/Questions/Q20/TargetCuts.lean) is verified from local estimates. Lean also proves the [one-cut bound](LocalPerfectoid/Questions/Q20/LaurentTransfer.lean), [constructs the weights](LocalPerfectoid/Questions/Q20/ShellRadii.lean) and [tests the base lattice](LocalPerfectoid/Questions/Q20/ShellPB.lean) on the rational annuli. [The full assertion](LocalPerfectoid/Questions/Q20/EtaleReduction.lean) is equivalent in Lean to finite étale perfectoid ascent with $p$ invertible. This input is [Scholze, Theorem 6.1(i)](https://arxiv.org/pdf/1709.07343#page=26), still external to the formal proof. |
| 21 | [Field test](LocalPerfectoid/Shared/FibreStableResults.lean), [`problem21_ring` and `problem21_space`](LocalPerfectoid/Questions/Q21/ResidueCriterion.lean) | All completed residue fields can be perfectoid on a stably uniform nonperfectoid domain. In characteristic $p$, simultaneous approximation of their roots at one fixed precision gives an exact criterion for complete uniform Tate rings, and for the space when sheafy. The [finite étale tower](LocalPerfectoid/Questions/Q21/Geometric.lean) over any characteristic-$p$ perfectoid field has stably uniform, sheafy completed limit and perfectoid completed residue fields everywhere. Neither the ring nor the space is perfectoid at any prime. Lean verifies the [adic tilde-limit comparison](LocalPerfectoid/Questions/Q21/AdicLimit.lean). See the [proof](notes/Problem21Sheafy.md). |
| 22 | [`problem22`](LocalPerfectoid/Questions/Q22/FinitePreservation.lean) | A continuous map of perfectoid Tate rings at a common prime is module finite iff its tilt is module finite. See the [direct proof](notes/Problem22Lean.md). |
| 23 | [`problem23` and `problem23_endomorphism`](LocalPerfectoid/Shared/TameMain.lean) | For every prime an isometric automorphism sends $t$ to an element transcendental over the completed maximal tame field. [Proof](notes/Problems23and36.md). |
| 24 and 28 | [`problem28`](LocalPerfectoid/Shared/Problem28.lean), [`problem28_stable_Cp`](LocalPerfectoid/Shared/MixedSpace.lean) | Multiplication by a nonzero element of a perfectoid Tate domain is an isometry with closed image. The element dies on a nonempty rational open. The completed rational localisation is nonzero and nonflat. The examples exist in every prime characteristic and over each $\mathbf C_p$. |
| 25 | [Gauss path](LocalPerfectoid/Questions/Q25/TwentyFivePoint.lean) | For a finite flat self-map of a closed $d$-dimensional polydisc, the Jacobian of the reduced $d$-th iterate vanishes exactly when the completed Gauss field is perfectoid. The [affinoid theorem](notes/Problem25Affinoid.md) gives a fixed-precision test on a nonzero strict affinoid with any finite endomorphism and proves invariance under arbitrary finite scalar extension. [GaussStability.lean](LocalPerfectoid/Questions/Q25/GaussStability.lean) proves the bounded generic-field test for every nonzero strict affinoid with a finite endomorphism over any perfectoid field. The proof includes [Gauss stability in mixed characteristic](notes/Problem25Affinoid.md#the-bounded-test-from-stability-of-the-gauss-fraction-fields). The test is equivalent to [local density on perfectoid charts](LocalPerfectoid/Questions/Q25/LocalCriterion.lean) through each path and existence of a globally dense perfectoid affinoid tilde-limit. On a [prescribed uniform sheafy affinoid model](notes/Problem25Affinoid.md#global-density-on-a-prescribed-affinoid-model) with local approximation, the criterion detects perfectoidness on that model, equivalently [perfectoidness of all rank-one completed residue fields](LocalPerfectoid/Questions/Q25/ModelResidue.lean). [One rank-one completed residue field per component](notes/Problem25Affinoid.md#a-finite-test-by-completed-residue-fields) suffices on the reduced stabilized image. A [polynomial test](LocalPerfectoid/Questions/Q25/RegularModel.lean) verifies the presentation condition for weakly regular equations with radical reduction. [DigitTest.lean](LocalPerfectoid/Questions/Q25/DigitTest.lean) tests a single iterate on the coordinate images of any strict presentation by finitely many equations with power-bounded unknowns. The depth can be chosen before the endomorphism. The theorem does not bound the iterate. [FormalExtension.lean](LocalPerfectoid/Questions/Q25/FormalExtension.lean) proves the bounded generic-field test for a class of nonreduced models. [Computing on the polynomial model](notes/Problem25Affinoid.md#computing-the-field-test-on-the-polynomial-model). [The atlas test](LocalPerfectoid/Questions/Q25/AtlasCriterion.lean) proves automatic affinoidness of perfectoid limits of finite strict affinoid towers in the stationary case. [Periodic affinoid covers](LocalPerfectoid/Questions/Q25/PeriodicAtlas.lean) give a return-map test for nonaffinoid dynamics. [Ambient density and perfectoidness of the prescribed space](LocalPerfectoid/Questions/Q25/TildeCriterion.lean). For arbitrary dynamics [the pathwise criterion](LocalPerfectoid/Questions/Q25/PathCover.lean) tests a prescribed sheafy cone by finite-level sections and boundedness, with no periodicity or uniformity assumption. [Existence and universality](LocalPerfectoid/Questions/Q25/LocalExistence.lean) for arbitrary analytic adic dynamics reduce to individual uniform charts on path neighbourhoods and the power test on X. [Detection on any stably uniform model](LocalPerfectoid/Questions/Q25/SeparateCovers.lean). [The finite-stage criterion](LocalPerfectoid/Questions/Q25/FiniteDynamics.lean) characterizes existence of a perfectoid tilde-limit for every finite endomorphism of a locally noetherian analytic adic space over a perfectoid field. The [affinoid inverse image theorem](LocalPerfectoid/Questions/Q25/StrongFinite.lean) gives the charts from target-local finiteness. In the quasicompact case test one finite cover of the original space. [Effective descent of finite modules on Laurent covers](LocalPerfectoid/Questions/Q25/LaurentFinite.lean) over strongly noetherian Tate rings, [descent of finite algebras](LocalPerfectoid/Questions/Q25/AlgebraFinite.lean) and [construction of sheafy finite models](LocalPerfectoid/Questions/Q25/FiniteModel.lean). |
| 26 | [`question26` and `exists_quasicoherent`](LocalPerfectoid/Questions/Q26/TwentySixMain.lean) | A quasicompact perfectoid space is nonaffinoid although every quasi-coherent analytic module is flasque, with vanishing positive cohomology on every open. [Proof](notes/Problem26.pdf). |
| 30 | [A nonnoetherian analytic stalk](LocalPerfectoid/Questions/Q30/Solution.lean) | For every prime, a complete [strongly noetherian](LocalPerfectoid/Questions/Q30/Strong.lean) Tate domain of that characteristic and [dimension one](LocalPerfectoid/Questions/Q30/Dimension.lean) has a nonnoetherian [local ring](LocalPerfectoid/Questions/Q30/Analytic.lean) at a rank-one point of support zero. The [stalk](LocalPerfectoid/Questions/Q30/Structure.lean) has dimension zero and countably infinite cotangent dimension. Its maximal ideal has elementwise zero $p$-th powers but is not nilpotent. The [example](notes/Problem30Stalk.md) is nonuniform. |
| 32 | [`problem32_any_radius`](LocalPerfectoid/Questions/Q32/AnyRadius.lean) | Lean proves sheafiness for Banach quotients at **arbitrary positive real polyradii**, including singular and nonreduced algebras. [The proof](notes/Problem32Radii.md) constructs a perfectoid extension and a continuous module retraction. [Strict affinoids](LocalPerfectoid/Questions/Q32/IndMain32.lean) also allow algebraic quotient presentations. |
| 34 | [`problem34_three`](LocalPerfectoid/Shared/AdicFibreResults.lean), [`problem34_nonfinite_three` and `problem34_finite`](LocalPerfectoid/Questions/Q34/FiniteAdicFibres.lean) | An affinoid perfectoid base and perfectoid completed fibres do not suffice, even with a stably uniform affinoid total space. The morphism is not finite. The completed fibre criterion holds for finite maps in characteristic $p$ under the stated uniformity assumptions. |
| 35 | [`problem35`](LocalPerfectoid/Questions/Q35/Problem35.lean) | A complete Hausdorff uniform Tate pair admits no map to a stably uniform pair inducing a bijection on spectra and isomorphisms of completed residue fields. [Proof by glued discs](notes/Problem35Lean.md). |
| 36 | [`problem36_additive` and `problem36_distance_lt`](LocalPerfectoid/Questions/Q36/Additive.lean), [`problem36_criterion`](LocalPerfectoid/Shared/TameMain.lean), [`problem36_abstract_criterion` and `answers23_36`](LocalPerfectoid/Shared/TameStatements.lean) | Exact criteria for continuous and abstract maps. Tame algebraicity is sufficient but unnecessary for continuous maps. No parameter-only criterion works for abstract maps. The [finite minima](LocalPerfectoid/Questions/Q36/Minima.lean) converge to the distance. [Proper isometries and density](LocalPerfectoid/Questions/Q36/Proper.lean) are unconditional. [The supremum of the distance to the image](LocalPerfectoid/Questions/Q36/Distance.lean) over proper isometries is the norm of the parameter. |
| 37 | [`answer37` and `problem37`](LocalPerfectoid/Questions/Q37/ThirtySeven.lean) | There is a complete strongly noetherian Tate ring whose underlying ring is a field, hence excellent, but whose one-variable Tate algebra fails the G-ring condition. [Proof](notes/Problem37.pdf). |
| 39 | [Intrinsic criterion](LocalPerfectoid/Questions/Q39/Solution.lean) · [proof](notes/Problem39Intrinsic.md) | For a Tate affinoid with any plus-ring, bounded integral adic cohomology through degree $j$ is characterized by a test on its abstract ring. This includes nonreduced algebras and arbitrary ring isomorphisms. A Tate presentation gives [simultaneous denominator-one equations](LocalPerfectoid/Questions/Q39/PlusCriterion.lean). For every complete Hausdorff strongly noetherian Tate pair there is also an [array test on the plus-ring](LocalPerfectoid/Questions/Q39/ArrayTest.lean). |
| 40 | [`Tower.problem40_three`](LocalPerfectoid/Questions/Q40/AdicTowerResults.lean) | The identity tower on the example for 34 has perfectoid tilde-limits on every fibre and no perfectoid tilde-limit globally. The proof checks both topology and [density from the ring colimit](LocalPerfectoid/Questions/Q40/AdicTowerRingImage.lean). |

The original shared examples for 4, 6, 21, 34 and 40 work for every odd prime. For 34 and 40 the fibre means a categorical pullback in adic spaces along the spectrum of the completed residue field with the valuation ring at the given point, including higher ranks. Under this convention 34 contradicts the proposer’s affinoid comment as written. See the [fibre and tower argument](notes/AdicFibresLean.md). The identity tower addresses the general question in 40. The motivating abelian-variety example has additional structure.

## Arguments for review

For Problem 39 the [intrinsic unit test](notes/Problem39Intrinsic.md) and [denominator-one criterion](notes/review/Problem39Modules.md#5a-a-test-at-denominator-one) for Tate affinoids are checked in Lean. The [alternative roots-of-units argument](notes/review/Problem39.md), the stronger integral comparison and the [extension to arbitrary radii](notes/review/Problem39Modules.md) remain arguments for review.

The proposed [diamond quotient criteria and obstruction for 16](notes/review/Problem16.md) and [uniform completion proof for 20](notes/review/Problem20.md) go beyond the Lean results in the table. In 20 the [one-equation theorem](LocalPerfectoid/Questions/Q20/UniformApprox.lean) holds for every integral perfectoid ring, including rings with $p$-torsion. Lean proves the [perfectoid radical quotient and simultaneous collision approximation](LocalPerfectoid/Questions/Q20/Applications.lean). [Finite-group descent](LocalPerfectoid/Questions/Q20/Scaled.lean) handles nonsplit equations over a given perfectoid splitting ring with fixed ring $A$. For $p$ invertible the [full Kummer algebra of a unit](LocalPerfectoid/Questions/Q20/KummerPerfect.lean) is unconditional. For $p$ invertible the [ramification proof](notes/Problem20Tame.md) covers tame cyclic actions with enough roots of unity and all elementwise quadratic equations, including wild involutions at $p=2$ with the base as fixed ring. The [prime-order theorem](LocalPerfectoid/Questions/Q20/PrimeCase.lean) handles even wild actions with arbitrary torsion, without roots of unity in the hypotheses. The [extension step](LocalPerfectoid/Questions/Q20/ExtensionAny.lean) and [solvable induction](LocalPerfectoid/Questions/Q20/SolvableAny.lean) remove the group-order hypothesis altogether for finite solvable groups. Construction of the general cover remains open in Lean. The question explicitly allows uniform completion. The argument leaves ordinary completion in a separately prescribed topology open.

The [proof for Problem 11](notes/Problem11Lean.md) follows the formalisation. The [original drafts](notes/review/Problems9-11-review.pdf) use different models. The [analytic argument for 9](notes/Problem9Tate.md) develops the earlier draft and uses the actual graph equations on the extension. The verified negative answer to 9 uses complexification of a square-zero extension. See the [proof](notes/Problem9Lean.md) and the [independent formulation](LocalPerfectoid/Shared/NineQuestion.lean).

## Problem 32

The main theorem [`LocalPerfectoid.ScottishBook.problem32`](LocalPerfectoid/Questions/Q32/IndMain32.lean) takes a continuous structure map $K\to A$. It uses Tau Ceti's `IsPerfectoidField` and `IsPerfectoidTateRing` at the same prime and requires no choice of norm on $A$. The conclusion `IsSheafyRing (CompletedTensor K A B)` quantifies over all rings of integral elements. Both characteristics are covered. The Lean statements use `Type 0`.

Here $T_n=K\langle X_1,\ldots,X_n\rangle$ has unit polyradius. The intrinsic statement assumes `IsAffinoidAlgebra K B` on the complete ultrametric normed $K$-algebra $B$. This means there exists a surjective algebra map $T_n\to B$. The open quotient property follows in Lean. The theorem `problem32_presentation` accepts an open quotient presentation of a topological algebra directly. In `problem32_quotient` the input is just $n$ and **any ideal** $J\subseteq T_n$ in addition to $K,A$ and the perfectoid hypotheses. The [extension to arbitrary positive real polyradii](notes/Problem32Radii.md) uses the strict theorem after a perfectoid scalar extension and a continuous constant-coefficient projection.

The final statement check [`Problem32Check.structureSheaf`](Audit.lean) starts directly from an ideal of the Tate algebra. Its conclusion is the category-theoretic sheaf condition `Presheaf.IsSheaf` for the structure presheaf on the adic spectrum, for every ring of integral elements and every compatible pair of definition. It also prints the transitive axioms of this formulation.

1. [`problem32_charts`](LocalPerfectoid/Questions/Q32/IndMain32.lean) proves flatness over $T_n$ and closedness of every extended coefficient ideal on every iterated rational chart of $A\widehat\otimes_K T_n$. The [induction](LocalPerfectoid/Questions/Q32/IndIdeals32.lean) uses [prime reduction](LocalPerfectoid/Questions/Q32/Desc32Oka.lean), [Weierstrass division](LocalPerfectoid/Questions/Q32/IndWeier32.lean) and a [finite module presentation](LocalPerfectoid/Questions/Q32/IndAlg32.lean).
2. The key [closed embedding](LocalPerfectoid/Questions/Q32/IndRegular32.lean) comes from [small translations](LocalPerfectoid/Questions/Q32/IndAct32.lean), [Laurent covers](LocalPerfectoid/Questions/Q32/IndLaur32.lean) and [finite differences](LocalPerfectoid/Questions/Q32/IndDiff32.lean) on a possibly nonuniform quotient. Strictly increasing scalar norms keep every nonempty sum of shifts in an annulus on which the translated polynomial is a unit.
3. [Quotient descent](LocalPerfectoid/Questions/Q32/Desc32Transfer.lean) gives Laurent gluing downstairs. The proof never assumes that $B$ is reduced, seminormal or a complete intersection.

The [proof guide](notes/TensorLean.md) also lists the earlier special cases. The [alternative induction](notes/Problem32Induction.md) uses an auxiliary power series variable. The six-page proof follows the checked scalar argument.

## Problem 7

The two counterexamples of Christopher Birkbeck and Alex Torzewski are included as a git submodule. Use [the separate instructions](LocalPerfectoid/Questions/Q07/README.md) for its pin and proof checks. The main build does not require the submodule. The authors report successful Comparator checks at the pinned revision. The independent integration audit has not been run against their Lean 4.33.0 build here.

## Inspect the statements

```lean
import LocalPerfectoid
open LocalPerfectoid.ScottishBook
#print LocalPerfectoid.Statement
#print MixedObstructionOver
#print ScottishBook.Question02.PerfectoidSpaceCounterexample
#check ScottishBook.Question02.negative_answer
#check ScottishBook.Question02.perfectoid_space_over
#print axioms ScottishBook.Question02.negative_answer
#print NoStableReplacement
#print NonfiniteFibreCounterexample
#print Tower.IdentityTowerCounterexample
#print ScottishBookQuestions.Question1
#print ScottishBookQuestions.IsCompletedTame
#print ScottishBookQuestions.Question23
#check answer1
#check answers23_36
#check ScottishEleven.problem11_strong
#check ScottishEleven.problem11_union
#check ScottishEleven.isOpenImmersion_iff_sheaf_gluing
#check problem36_abstract_criterion
#check problem36_criterion
#check problem36_additive
#check problem36_distance_lt
#check problem3
#check problem12_cont
#check LocalPerfectoid.NonTate.problem10_pair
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

The optional first command fetches the pinned dependencies with shallow Git history and requests only the relevant Mathlib cache entries. An initial installation needs network access and several GB of disk space. If the cache is unavailable, Lake can build the missing modules from source. For an existing checkout with dependencies available, the verification commands are

```bash
python3 scripts/check_layout.py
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

The [recorded build and axiom audit](intrinsic18-verification.log), preserved from the original source revision `a2363fa4ef848f9783896321d1ec950e2fd9a00f`, checked the original 354-module main project. That historical audit counted 5,246 declarations, of which 3,951 were theorem declarations including generated ones. The [audit source](Audit.lean) checks both the propositions and their dependencies. The [earlier clean build](verification.log) predates the three field questions. The audit rejects project axioms and transitive dependencies outside `propext`, `Classical.choice` and `Quot.sound`. It inspects declarations by their originating module. Problem 7 has [its own check](LocalPerfectoid/Questions/Q07/README.md).

Run the following command after building. It uses one temporary export file at a time.

```bash
bash replay.sh
```

The replay retains the thirteen original export groups and adds [the explicit question comparisons](questions.json) as a fourteenth group. The table records the historical checks of the original groups; no historical log is evidence for compilation or replay of the new layout. Current [Lean CI](.github/workflows/lean.yml) builds the reorganized main project and runs its axiom audit. A fresh full replay must be run separately with `bash replay.sh`. Nanoda verifies the dependency closures under the same three-axiom policy. The counts overlap. The last column records the result from `leanchecker-paranoid --from-export`.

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

[SHA256SUMS](SHA256SUMS) covers repository regular files except itself. Regenerate it with `python3 scripts/update_checksums.py` after changing source files. The Problem 7 submodule is pinned by its Git commit and [REVISION](LocalPerfectoid/Questions/Q07/REVISION). The [audit script](LocalPerfectoid/Questions/Q07/audit.sh) compares these identifiers with the checked-out submodule.

The adapted portions of Tau Ceti’s Laurent gluing proofs in [NilSheafyExact.lean](LocalPerfectoid/Questions/Q32/NilSheafyExact.lean) and [NilSheafyTransfer.lean](LocalPerfectoid/Questions/Q32/NilSheafyTransfer.lean) retain their original notices. See [LICENSE-TauCeti](LICENSE-TauCeti).
