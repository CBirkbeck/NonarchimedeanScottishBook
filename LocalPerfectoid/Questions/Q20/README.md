# Problem 20 — Seminormal integral extensions

Over an **integral perfectoid** ring the [ordinary $p$-adic completion](Integral.lean) of every integral Swan-seminormal algebra is integral perfectoid. The theorem allows arbitrary $p$-torsion and includes the actual seminormalization of every finite algebra. The [proof](../../../notes/Problem20Adic.md) combines the Tate theorem, descent of individual roots and a pullback along the reduced special fibre.

The uniform completion of every integral Swan-seminormal algebra over a complete Hausdorff perfectoid Tate ring is perfectoid. This includes the Swan seminormalization of any finite algebra. For a reduced finite free algebra of rank two the Swan seminormalization can be infinite, with Hausdorff module topology whose separated completion is not even a Huber ring. This happens in both characteristics. Every integral Swan algebra has geometrically reduced fibres. For finite algebras, Swan seminormality is equivalent to reducedness and formal unramifiedness. The ordinary separated completion of every finite Swan algebra in its module topology is perfectoid even without separatedness, flatness or finite presentation. These results hold for every prime, including two, with arbitrary p-torsion. A finite algebra of finite presentation is Swan-seminormal exactly when it is étale. Every radical ideal of the base is algebraically idempotent, every reduced quotient is Swan-seminormal, and every noetherian quotient is a finite product of fields.

[The general theorem](SwanGeneral.lean) proves perfectoidness of the uniform completion of every integral Swan-seminormal algebra $B$ over a complete Hausdorff perfectoid Tate ring $A$ at any prime. This includes the actual Swan seminormalization of a finite algebra, via `ScottishTwenty.swan_finite`. The [challenge](Challenge.lean) uses the integral closure $B^+$ of $A^\circ$ in $B$. For each pseudo-uniformizer $w$ of $A$, the sets $w^nB^+$ give the neighbourhoods of zero. The theorem proves uniformity before completion and perfectoidness of the separated completion. It places no finiteness or subintegrality requirement on $B$ and allows $p$-torsion.

The [rank-two example](../../../notes/Problem20Double.md) shows why finiteness of the Swan algebra matters. For a reduced finite free algebra of rank two the Swan seminormalization can have Hausdorff module topology with no countable neighbourhood basis. Its ordinary separated completion is then not a Huber ring, whereas its uniform completion is perfectoid. Lean proves this for every prime in both characteristics. The choice of ordinary topology here is Mathlib's `moduleTopology` over the original base.

[The ordinary completion theorem](SwanFibers.lean) applies to **every finite Swan algebra**, even with non-Hausdorff module topology. Its separated completion is perfectoid. For finite algebras, Swan seminormality is equivalent to reducedness and formal unramifiedness. For arbitrary integral Swan algebras the [fibre theorem](../../../notes/Problem20Fibres.md) proves geometric reducedness at every prime. The argument uses the uniform completion theorem for the splitting algebra and algebraic radical ideals for the congruences on roots.

For a finite algebra of finite presentation over a complete Hausdorff perfectoid Tate ring, [Swan seminormality is equivalent to étaleness](FiniteSwan.lean). The [proof](../../../notes/Problem20FinitePresentation.md) establishes automatic separatedness for reduced targets, then obtains projectivity by approximating relations by products of relations. No topology on the target or flatness hypothesis is needed. In particular every finitely generated radical ideal of the base is idempotent.

For a perfectoid base which is a bounded product of normed fields with elements $u_i$ satisfying $1<\lVert u_i\rVert\le C$ uniformly, [ordinary completion](FiniteSwan.lean) works for every finite Swan algebra. This uses divisibility at all primes and allows infinitely many relations. The [DVR test](ArcDVR.lean) has an impossible premise by the following theorem.

[Every radical ideal is idempotent](RadicalIdempotent.lean) in a complete Hausdorff perfectoid Tate ring, even when the ideal is nonclosed. The [proof](../../../notes/Problem20Radical.md) expresses each $d$ as $y^2b+t^2e$ with $y,t$ in the algebraic radical of $(d)$. Products of radical ideals equal their intersections. [Every reduced quotient is Swan-seminormal](RadicalSwan.lean), and the sum of two radical ideals is radical without taking any closure. Every noetherian quotient is a finite product of fields, and under any map to a local noetherian ring the preimage of the maximal ideal is the kernel.

[Perfectoidness in the module topology](SwanOrdinary.lean) is equivalent to Swan seminormality for every finite $A$-algebra $B$ with Hausdorff module topology. Finiteness here is required of $B$ itself. The [proof](../../../notes/Problem20Ordinary.md) identifies $B$ with its uniform completion via a closed conductor and a generic trace bound. When $p=0$ in $B$, the [ordinary completion](OrdinaryCharacteristic.lean) is perfectoid for any integral Swan-seminormal $B$ whose module topology is Tate, without assuming finiteness or separatedness.

The [exact criterion for ordinary completion](UnramifiedCriterion.lean) covers all finite $A$-algebras, even with non-Hausdorff module topology. The separated completion is perfectoid exactly when $\Omega_{B/A}=0$ and all nilpotents lie in the closure of zero. For reduced $B$ this is equivalent to reducedness of every algebraic fibre. The [proof](../../../notes/Problem20Unramified.md) constructs an [open surjection from a perfectoid Tate ring](UnramifiedPresentation.lean) onto every finite unramified algebra.

Over any absolutely integrally closed ring, every finite Swan-seminormal algebra is [unramified](SwanUnramified.lean). Thus over an absolutely integrally closed perfectoid Tate base the [ordinary completion theorem](../../../notes/Problem20Unramified.md#absolutely-integrally-closed-bases) for finite Swan algebras needs no separatedness hypothesis. Over general complete Hausdorff perfectoid Tate bases, [Swan seminormality is equivalent to reducedness and unramifiedness](HausdorffCriterion.lean) for finite algebras with Hausdorff module topology.

The [André cover](AndreCover.lean) splits any finite list of monic equations after extension of the integral base, faithfully flat modulo every power of the chosen parameter. [Tensor descent](EtalePurity.lean) proves perfectoidness of finite étale algebras in the module topology. This proves the input to [the full reduction](EtaleReduction.lean). The [actual rational charts](CanonicalTarget.lean) and [their scalar extensions](RegionPrefix.lean) supply the simultaneous local estimates used to glue across the ramification locus. The [proof of ascent](../../../notes/Problem20Etale.md) and [proof of the reduction](../../../notes/review/Problem20.md#42-reduction-to-the-perfectoidness-part-of-almost-purity) give the details.

### Supporting results and earlier criteria

[The radius theorem](ShellRadii.lean) constructs all the correction weights with no assumption about compatible roots of the cut parameter. The [uniform splitting estimate](LaurentTransfer.lean) holds for arbitrary Laurent cuts in a perfectoid Tate ring, with [strict exactness](LaurentExact.lean) from the three universal properties. The [rational annuli and the closed quotient](ShellPB.lean) detect power boundedness at all ranks. [Normalization](NormalLift.lean) reduces the general question to a power-bounded parameter at any prescribed scale. The specialization uses finite étale perfectoidness only on the open stratum.

[The perfectoid target theorem](TargetCuts.lean) proves the infinite gluing argument under explicit hypotheses on the finite Laurent cuts, including perfectoidness on the open pieces and uniform estimates. The [closed target](ClosedTarget.lean) comes from the induction hypothesis. Lean constructs [the map at the boundary](ToBoundary.lean), proves [perfectoidness of the pullback](GluedPerfectoid.lean) and [identifies its fixed ring](GluedFixed.lean). The [target test](TargetReduction.lean) requires only a map from the given finite algebra to this perfectoid ring over the base.

[The trace-minor theorem](GramTest.lean) gives an equivalent form of the general uniform completion question at each $p$, with the perfectoid base $A$ allowed to vary. Take a finite reduced algebra $B$ with an action of a finite group $G$ and $A=B^G$. Take $d\in pA$ such that $B[1/d]$ is étale over $A[1/d]$. Put $I=\overline{\sqrt{dA}}$. The induction step says that perfectoid uniform completion after Swan seminormalization for $B/\sqrt{IB}$ over $A/I$ implies the same for $B$ over $A$. Lean proves the equivalence, including preservation of invariants on the closed quotient and the finite étale locus produced by the trace minors.

[The nonsplit derivative criterion](NonsplitCritical.lean) applies to a monic polynomial $F$ over $S=A^\circ$ when $F'=cH^n$, $c$ is a unit in $S$, $H$ is monic and separable over $S$, and $0\le n<p$. Here separable means that $H,H'$ generate the unit ideal in $S[X]$. In particular [a separable derivative with unit leading coefficient](SeparableDerivative.lean) suffices. The critical values may vanish or coincide. These hypotheses concern only finite equations over the original base.

[Correction on a sequence of annuli](ShellRoots.lean) gives compatible approximate Frobenius lifts with a prescribed value modulo null sequences under explicit Laurent splitting and decay estimates.

[Separated tame critical sections](CriticalSeparated.lean) give an affirmative result in unbounded degree. Over $S=A^\circ$ suppose the monic polynomial $F$ satisfies $F'=c\prod_i(X-a_i)^{n_i}$ with $c$ and all pairwise differences units. Require $(X-a_i)^{n_i+1}\mid F-F(a_i)$ for each $i$. This last condition is automatic for simple critical points, and more generally when the integers up to each $n_i$ are non-zero-divisors. Then the uniform completion of the Swan seminormalization of $A[X]/F$ is perfectoid. The critical values may vanish and no roots of them need be chosen over $S$.

[Scalar descent](BaseDescent.lean) for the monogenic assertion applies to any embedded perfectoid base that is the fixed ring of a finite group acting continuously on a perfectoid extension. [Fixed subalgebras](FixedCompletion.lean) of arbitrary integral algebras with perfectoid uniform completion have perfectoid uniform completion, including wild actions. [Subintegral enlargement](PassSwan.lean) also preserves this property.

[Reduction to generically étale prime-degree equations](EtaleTest.lean) fixes the residue prime $p$ and an arbitrary bound $m$. Over **all** complete Hausdorff perfectoid Tate bases, Problem 20 for the uniform completion is equivalent to the following restricted assertion. Test the Swan seminormalization of $R[X]/(F)$ only for monic $F$ of prime degree above $\max(m,p)$ such that the root algebra becomes finite étale after inverting one nonzerodivisor in $R$. The test concerns the uniform completion over $R$ itself, including the ramification locus. The proof changes the base by a split perfectoid extension and specializes back.

[Successive adjunctions](TowerFamily.lean) allow coefficients from the algebra generated by all earlier stages. At each stage one may adjoin arbitrary families of radicals of positive exponent and roots of monic equations of degree at most four. There is no common bound on the number of stages used by an element. The construction uses [wreath products](Wreath.lean). For the general finite problem it suffices, at each fixed base, to prove the group assertion for [simple alternating groups](Doubled.lean). In an individual finite group action perfectoidness can be tested [on the fixed algebra of any solvable subgroup](FixedAny.lean), including a Sylow subgroup, or by [a lifting test on trace-zero elements](TraceOrbit.lean).

[The solvable-group theorem](SolvableAny.lean) holds for every prime with arbitrary torsion. If a finite solvable group acts on an integral Swan-seminormal extension with fixed ring the embedded perfectoid Tate base, the specified uniform completion is perfectoid. [The target theorem](TargetAny.lean) constructs a perfectoid splitting target even for nonreduced invariant algebras. The proofs use [wild prime actions](PrimeCase.lean), [equivariant Swan enlargement](EnlargeAny.lean) and [completion of invariants](OrbitClosed.lean) without division by a group order.

Consequently [SwanObject.family_any](RadicalFamily.lean) applies to any family of algebra generators, each satisfying either a monic equation of degree at most four or a positive power equation over the base. Further relations are unrestricted. [SwanObject.four_generators_any](QuarticAny.lean) handles every finite algebra generated by at most four elements **as a module**, with no factorial or flatness condition. These are theorems for the uniform completion of the actual Swan seminormalization. They include the wild primes 2 and 3. The arguments below with a unit hypothesis give earlier special cases.

[Quadratic algebras](QuadraticPerfect.lean) require no condition on 2. The uniform completion of the Swan seminormalization is perfectoid for every finite algebra generated as a module by at most two elements over the perfectoid Tate base. More generally allow any family of algebra generators satisfying monic equations of degree at most two, with arbitrary extra relations. [Wild involutions](VerticalAction.lean) at the prime 2 are the key new case.

[Solvable descent](Solvable.lean) works whenever the group order is a unit. [Tame radicals](TameGenerators.lean) may have different exponents prime to $p$ and arbitrary additional relations. [The small degree theorem](SmallDegree.lean) proves perfectoid uniform completion for the Swan seminormalization of every finite algebra with minimum number $d\le4$ of module generators and $d!$ invertible, including $d<p$.

[Unscaled approximation](Unscaled.lean) gives $f\mid h^{q+1}$ with $h^q\equiv f\bmod t_1$ over every integral perfectoid ring for $q=p^k$ and $t_1^p$ associated to $p$. [Tame cyclic descent](TameAny.lean) proves perfectoid uniform completion of an integral Swan-seminormal extension with a cyclic action of period prime to $p$ and fixed ring the complete Hausdorff perfectoid Tate base, even with $p$-torsion.

For $p$ invertible the uniform completion theorem holds for integral Swan extensions carrying an action of any finite solvable group with the base as fixed ring. No roots of unity are assumed. It also holds for the seminormalization of any algebra generated by roots of arbitrary positive power equations and monic equations of degree at most four, allowing additional relations. The general uniform-completion question is equivalent to testing monic equations one at a time, and also to testing all symmetric group actions with the prescribed invariants. With $p$ invertible, [SpecialCriterion.lean](SpecialCriterion.lean) reduces the group problem to Swan seminormality of the ordinary reduced special fibre of the invariant extension, using countable products to obtain uniform estimates. For every finite group, [FibreTest.lean](FibreTest.lean) gives an exact fixed-point ideal test modulo $p$ and any pseudo-uniformizer $w$, even with $p$-torsion. It suffices to test [regular permutations of prime-power order](RegularPermutation.lean) on all Swan algebras with the specified invariants. Over an integral perfectoid ring or a complete Hausdorff perfectoid Tate ring, a finite algebra is [étale exactly when it is projective and Swan-seminormal](SwanCriterion.lean). The [ascent of Swan seminormality along finite étale maps](RootDescent.lean) holds over every Swan-seminormal base. A finite projective Swan model over the base lattice suffices for [perfectoid uniform completion](SwanCriterion.lean), even with $p$-torsion. With projectivity only over the Tate base, Lean [identifies the completion assertion](EtaleBridge.lean) with perfectoidness in the ordinary module topology. The [separation bound](../../../notes/review/Problem20.md#19-fixed-point-ideals-including-nonsolvable-actions) also applies to wild groups. See [Family.lean](Family.lean) and the [proof](../../../notes/review/Problem20.md#17-separate-covers-for-the-generators).

For $p$ invertible, any integral Swan-seminormal quotient of $A[X]/(X^p-a)$ has perfectoid uniform completion. The radicand $a\in A$ is arbitrary. No primitive roots of unity are required. See [Radical.lean](Radical.lean) and the [proof](../../../notes/review/Problem20.md#11-frobenius-before-completion-and-an-arbitrary-radical).

With $p$ invertible, Lean constructs perfectoid covers from ordinary cyclic splitting algebras of order $p$ with fixed ring the base. These algebras may vary with the element and may be ramified or nonreduced. See [PrimeSplit.lean](PrimeSplit.lean) and the [proof](../../../notes/review/Problem20.md#10-constructing-a-perfectoid-cyclic-splitting-cover-in-lean).

[SwanLimit.lean](SwanLimit.lean) proves Swan seminormality of the base by estimating the integral difference map on a Laurent cover. The [proof](../../../notes/review/Problem20.md#a-direct-proof-of-seminormality-in-lean) works for all primes.

[Sharp.lean](Sharp.lean) constructs almost roots with exact principal divisibility. [TameAction.lean](TameAction.lean) applies this to cyclic actions and elementwise quadratic equations. See the [ramification argument](../../../notes/Problem20Tame.md).

[WildCompletion.lean](WildCompletion.lean) treats quadratic equations over the base lattice at every prime invertible in the Tate ring, using [a uniform estimate at two](WildQuadratic.lean).

[WildCyclic.lean](WildCyclic.lean) handles actions of order $p$ with a cyclotomic parameter. The [proof](../../../notes/Problem20Tame.md#wild-cyclic-actions) combines Swan division with uniform estimates in a reduced quotient of sequences.

[PrimeAction.lean](PrimeAction.lean) removes the cyclotomic parameter by proving Swan ascent and descending Frobenius through the cyclotomic factor.

See the [proof guide](../../../notes/SevenQuestions.md) for the hypotheses and proof.

## Mixed-characteristic ingredients

[FourierApprox.lean](FourierApprox.lean) constructs coefficientwise uniformly Cauchy arrays supported on finite groups of $p$-power roots of unity, with explicit Fourier decay and uniform decay for products of twisted conjugates. The [construction](../../../notes/Problem20Fourier.md) uses truncated cyclotomic products. The distance calculations, initial approximation, subsequent phases and finite Fourier inversion are proved in the six supporting Fourier modules.

[Kummer.lean](Kummer.lean) obtains compatible roots of a unit multiple of $p$ and Frobenius surjectivity modulo $p$ for an integral perfectoid ring. The normalized Kummer coordinates generate an integral extension retaining these properties. [KummerTrace.lean](KummerTrace.lean) constructs a linear retraction of the full monic algebra with an explicit bound on integral elements. [UniformApprox.lean](UniformApprox.lean) combines compatible finite trace formulas with the Fourier arrays and proves the [integral limit theorem](../../../notes/Problem20Integral.md). The proof keeps track of the principal quotients throughout the limit.

[Applications.lean](Applications.lean) gives the perfectoid radical quotient, ideal lattice and simultaneous collision results. It proves perfectoidness of the uniform completion of any Swan-seminormal subalgebra of a finite power of the base and, more generally, of integral Swan-seminormal algebras with elementwise split equations over the power-bounded subring. No restriction on the residue prime or the characteristic is needed.

## Nonsplit equations

[Scaled.lean](Scaled.lean) proves the uniform-completion assertion for integral Swan-seminormal algebras when a perfectoid ring $P$ with a continuous finite group action has $A=P^G$ topologically and splits an equation for each bounded element. Roots need no boundedness or ordering hypothesis. [Mono.lean](Mono.lean) treats every Swan-seminormal quotient of a single equation split by the cover, and every Swan-seminormal subalgebra of a finite power of $P$. The general theorem uses the trace induction and the finite étale theorem to supply the target. See [the descent argument](../../../notes/Problem20Integral.md#descent-from-a-perfectoid-ring-with-a-finite-group-action).

For a nonzero complete Hausdorff perfectoid Tate ring $A$ in which $p$ is invertible and any $u\in(A^\circ)^\times$, [KummerPerfect.lean](KummerPerfect.lean) proves perfectoidness of the uniform completion of $A[X]/(X^p-u)$. This uses no splitting hypothesis. See the [divided difference argument](../../../notes/Problem20Integral.md#a-full-nonsplit-kummer-algebra).

## Challenge and solution

- [Challenge.lean](Challenge.lean) states the exact target as a proposition, without importing this question's final proof module.
- [Solution.lean](Solution.lean) imports the existing proofs and checks the target using the declarations below.

- `ScottishBook.Question20.general` for arbitrary integral Swan-seminormal extensions
- `ScottishBook.Question20.solution` in characteristic $p$
- `ScottishBook.Question20.split` for elementwise split equations in all characteristics

The challenge may use shared definitions and supporting lemmas. It is an explicit target, not a separate Mathlib-only development or a Comparator certificate. The import-closure check verifies that the corresponding final proof module is absent from the challenge's dependencies.

## Proof code

- [TwentyImproved.lean](TwentyImproved.lean)
- [TwentyDescentCover.lean](TwentyDescentCover.lean)
- [FixedApproximation.lean](FixedApproximation.lean)
- [TwentyMain.lean](TwentyMain.lean)
- [TwentyCollision.lean](TwentyCollision.lean)

This folder contains 5 relocated question-specific proof modules. Reused dependencies remain in [Shared](../../Shared/README.md); they are not duplicated. The [layout manifest](../../../layout-manifest.json) records every old and new source path. Existing theorem names are unchanged.

From the repository root, build this question with:

```bash
lake build LocalPerfectoid.Questions.Q20.Solution
```

The main `bash verify.sh` command builds all main-project questions and runs the module-origin axiom audit.

[All forty questions](../README.md) · [Statement scope](../../../STATEMENTS.md) · [Original Problem 20](https://scripts.mit.edu/~kedlaya/wiki/index.php?title=The_Nonarchimedean_Scottish_Book#Problem_20)
