# Problem 20 — Seminormal integral extensions

Lean proves Swan seminormality of complete Hausdorff perfectoid Tate rings, transfer through subintegral images, a precompletion criterion, and perfectoid uniform completion in characteristic p or with perfectoid splitting covers. For p invertible it treats cyclic actions of all prime or tame periods, ordinary order-p splitting algebras and seminormalizations of arbitrary quotients of radical equations of degree p. General nonsplit extensions remain.

For $p$ invertible the uniform completion theorem holds for integral Swan extensions with a cyclic action of prime period or of any positive period coprime to $p$, with the base as fixed ring. No roots of unity are assumed. It also holds for the seminormalization of any quotient of $A[X]/(X^p-a)$, including with arbitrary kernel. See [TameGeneral.lean](TameGeneral.lean) and the [proof](../../../notes/review/Problem20.md#12-seminormalization-and-arbitrary-support).

For $p$ invertible, any integral Swan-seminormal quotient of $A[X]/(X^p-a)$ has perfectoid uniform completion. The radicand $a\in A$ is arbitrary. No primitive roots of unity are required. See [Radical.lean](Radical.lean) and the [proof](../../../notes/review/Problem20.md#11-frobenius-before-completion-and-an-arbitrary-radical).

With $p$ invertible, Lean constructs perfectoid covers from ordinary cyclic splitting algebras of order $p$ with fixed ring the base. These algebras may vary with the element and may be ramified or nonreduced. See [PrimeSplit.lean](PrimeSplit.lean) and the [proof](../../../notes/review/Problem20.md#10-constructing-a-perfectoid-cyclic-splitting-cover-in-lean).

[SwanLimit.lean](SwanLimit.lean) proves Swan seminormality of the base by estimating the integral difference map on a Laurent cover. The [proof](../../../notes/review/Problem20.md#a-direct-proof-of-seminormality-in-lean) works for all primes.

[Sharp.lean](Sharp.lean) constructs almost roots with exact principal divisibility. [TameAction.lean](TameAction.lean) applies this to cyclic actions and elementwise quadratic equations. See the [ramification argument](../../../notes/Problem20Tame.md).

[WildCompletion.lean](WildCompletion.lean) treats quadratic equations over the base lattice at every prime invertible in the Tate ring, using [a uniform estimate at two](WildQuadratic.lean).

[WildCyclic.lean](WildCyclic.lean) handles actions of order $p$ with a cyclotomic parameter. The [proof](../../../notes/Problem20Tame.md#wild-cyclic-actions) combines Swan division with uniform estimates in a reduced quotient of sequences.

[PrimeAction.lean](PrimeAction.lean) removes the cyclotomic parameter by proving Swan ascent and descending Frobenius through the cyclotomic factor.

See the [proof guide](../../../notes/SevenQuestions.md) for the hypotheses and the remaining steps.

## Mixed-characteristic ingredients

[FourierApprox.lean](FourierApprox.lean) constructs coefficientwise uniformly Cauchy arrays supported on finite groups of $p$-power roots of unity, with explicit Fourier decay and uniform decay for products of twisted conjugates. The [construction](../../../notes/Problem20Fourier.md) uses truncated cyclotomic products. The distance calculations, initial approximation, subsequent phases and finite Fourier inversion are proved in the six supporting Fourier modules.

[Kummer.lean](Kummer.lean) obtains compatible roots of a unit multiple of $p$ and Frobenius surjectivity modulo $p$ for an integral perfectoid ring. The normalized Kummer coordinates generate an integral extension retaining these properties. [KummerTrace.lean](KummerTrace.lean) constructs a linear retraction of the full monic algebra with an explicit bound on integral elements. [UniformApprox.lean](UniformApprox.lean) combines compatible finite trace formulas with the Fourier arrays and proves the [integral limit theorem](../../../notes/Problem20Integral.md). The proof keeps track of the principal quotients throughout the limit.

[Applications.lean](Applications.lean) gives the perfectoid radical quotient, ideal lattice and simultaneous collision results. It proves perfectoidness of the uniform completion of any Swan-seminormal subalgebra of a finite power of the base and, more generally, of integral Swan-seminormal algebras with elementwise split equations over the power-bounded subring. No restriction on the residue prime or the characteristic is needed.

## Nonsplit equations

[Scaled.lean](Scaled.lean) proves the uniform-completion assertion for integral Swan-seminormal algebras when a perfectoid ring $P$ with a continuous finite group action has $A=P^G$ topologically and splits an equation for each bounded element. Roots need no boundedness or ordering hypothesis. [Mono.lean](Mono.lean) treats every Swan-seminormal quotient of a single equation split by the cover, and every Swan-seminormal subalgebra of a finite power of $P$. This leaves the existence of such covers in general. See [the descent argument](../../../notes/Problem20Integral.md#descent-from-a-perfectoid-ring-with-a-finite-group-action).

For a nonzero complete Hausdorff perfectoid Tate ring $A$ in which $p$ is invertible and any $u\in(A^\circ)^\times$, [KummerPerfect.lean](KummerPerfect.lean) proves perfectoidness of the uniform completion of $A[X]/(X^p-u)$. This uses no splitting hypothesis. See the [divided difference argument](../../../notes/Problem20Integral.md#a-full-nonsplit-kummer-algebra).

## Challenge and solution

- [Challenge.lean](Challenge.lean) states the exact target as a proposition, without importing this question's final proof module.
- [Solution.lean](Solution.lean) imports the existing proofs and checks the target using the declarations below.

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
