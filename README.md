# Perfectoid rings and the Nonarchimedean Scottish Book

This Lean 4 project uses [Tau Ceti](https://github.com/TauCetiProject/TauCeti) and Mathlib. Problem numbers refer to [Kedlaya’s list](https://scripts.mit.edu/~kedlaya/wiki/index.php?title=The_Nonarchimedean_Scottish_Book). The [research notes](notes/ScottishBookNotes.pdf) give the mathematics. The theorem statements linked below specify exactly what is verified.

**Problem 2 has uniform counterexamples both in characteristic $p$ and over $\mathbf C_p$.** The source is a complete Hausdorff uniform Tate domain with nonempty adic spectrum. Its rational cover is indexed by eight opens. Every completed rational localisation in that cover is perfectoid, for every pair of definition. On each nonempty member, Lean constructs an isomorphism of pre-adic spaces to a sheafy affinoid perfectoid model. The source fails to be perfectoid at any prime.

Both presentations fail the sheaf condition and stable uniformity. [SCOPE.md](SCOPE.md) explains the convention on a perfectoid rational cover of a nonsheafy presentation. The comparison with the functor obtained by sheafification is given in prose. The positive descent result for sheafy or stably uniform presentations is proved in characteristic $p$. The corresponding mixed-characteristic question with those extra assumptions remains unresolved here.

## Theorems

| Problem | Lean entry point | Conclusion |
| --- | --- | --- |
| 2 | [`solution`](LocalPerfectoid/Solution.lean), [`uniform_counterexample`](LocalPerfectoid/ScottishBook.lean) | Uniform counterexamples at every prime in equal characteristic. See the [construction](PROOF.md) and [failure of sheafiness](LocalPerfectoid/Descent.lean). |
| 2 | [`problem2_mixed_obstruction`](LocalPerfectoid/MixedGluing.lean), [`problem2_mixed`](LocalPerfectoid/MixedResults.lean) | Uniform counterexamples over every $\mathbf C_p$. [Rational stability](LocalPerfectoid/PerfectoidStable.lean) is proved for arbitrary perfectoid Tate rings. See the [proof](notes/MixedGluingLean.md). |
| 2 | [`problem2_sheafy` and `problem2_stably_uniform`](LocalPerfectoid/StableDescent.lean) | In characteristic $p$, the unique local roots glue on a sheafy presentation. |
| 3 | [`problem3`](LocalPerfectoid/InvariantFixed.lean) | For a complete Hausdorff perfectoid Tate ring, the fixed ring of a continuous finite group action is perfectoid. [Orbit coefficients](LocalPerfectoid/InvariantRoots.lean) treat groups of order divisible by $p$. |
| 4 | [`problem4_three`](LocalPerfectoid/FibreStableOpen.lean) | There exists a nonperfectoid stably uniform sheafy Tate domain with a proper dense principal Zariski open covered by perfectoid affinoids. |
| 6 | [`problem6_and_21_three`](LocalPerfectoid/FibreStableResults.lean) | There exists a stably uniform Tate domain which is not sousperfectoid. Even a scalar-compatible retraction without additivity or continuity is impossible. |
| 7 | [Birkbeck–Torzewski](Problem7/README.md) | Two uniform strongly sheafy domains fail stable uniformity. The second offending chart is still a domain. The [pinned Lean project](Problem7/upstream) has a separate toolchain and verification procedure. |
| 8 | [`problem8_sheafy` and `problem8_stablyUniform`](LocalPerfectoid/OtherProblem8.lean) | Independence from the ring of integral elements for general Huber rings, including comparison of rational sections across presentations. |
| 10 | [`problem10_pair`](LocalPerfectoid/OtherProblem10.lean) | A complete Huber domain with a nonempty analytic adic spectrum and no topologically nilpotent unit. |
| 12 | [`problem12_spa` and `problem12_cont`](LocalPerfectoid/InvariantSpectra.lean) | Restriction identifies both valuation orbit spaces with the corresponding spectra of invariants as topological spaces. Uses Tau Ceti's version of Hansen's quotient theorem. |
| 17 | [Strongly noetherian](LocalPerfectoid/OtherNoetherian.lean) and [perfectoid](LocalPerfectoid/OtherPerfectoid.lean) | A maximal ideal on a completed rational chart can contract to the nonmaximal zero ideal in each class. |
| 21 | [Field test](LocalPerfectoid/FibreStableResults.lean), [`problem21_ring` and `problem21_space`](LocalPerfectoid/ResidueCriterion.lean) | All completed residue fields can be perfectoid on a stably uniform nonperfectoid domain. In characteristic $p$, simultaneous approximation of their roots at one fixed precision gives an exact criterion for complete uniform Tate rings, and for the space when sheafy. The suggested finite étale tower case is separate. |
| 22 | [`problem22`](LocalPerfectoid/FinitePreservation.lean) | A continuous map of perfectoid Tate rings at a common prime is module finite iff its tilt is module finite. See the [direct proof](notes/Problem22Lean.md). |
| 24 and 28 | [`problem28`](LocalPerfectoid/Problem28.lean), [`problem28_stable_Cp`](LocalPerfectoid/MixedSpace.lean) | Multiplication by a nonzero element of a perfectoid Tate domain is an isometry with closed image. The element dies on a nonempty rational open. The completed rational localisation is nonzero and nonflat. The examples exist in every prime characteristic and over each $\mathbf C_p$. |
| 34 | [`problem34_three`](LocalPerfectoid/AdicFibreResults.lean), [`problem34_nonfinite_three` and `problem34_finite`](LocalPerfectoid/FiniteAdicFibres.lean) | An affinoid perfectoid base and perfectoid completed fibres do not suffice, even with a stably uniform affinoid total space. The morphism is not finite. The completed fibre criterion holds for finite maps in characteristic $p$ under the stated uniformity assumptions. |
| 35 | [`problem35`](LocalPerfectoid/Problem35.lean) | A complete Hausdorff uniform Tate pair admits no map to a stably uniform pair inducing a bijection on spectra and isomorphisms of completed residue fields. [Proof by glued discs](notes/Problem35Lean.md). |
| 40 | [`Tower.problem40_three`](LocalPerfectoid/AdicTowerResults.lean) | The identity tower on the example for 34 has perfectoid tilde-limits on every fibre and no perfectoid tilde-limit globally. The proof checks both topology and [density from the ring colimit](LocalPerfectoid/AdicTowerRingImage.lean). |

The examples for 4, 6, 21, 34 and 40 work for every odd prime. For 34 and 40 the fibre means a categorical pullback in adic spaces along the spectrum of the completed residue field with the valuation ring at the given point, including higher ranks. Under this convention 34 contradicts the proposer’s affinoid comment as written. See the [fibre and tower argument](notes/AdicFibresLean.md). The identity tower addresses the general question in 40. The motivating abelian-variety example has additional structure.

## Problem 32

For a perfectoid field $K$, a perfectoid Banach $K$-algebra $A$ and an affinoid $K$-algebra $B$, the target is sheafiness of $A\widehat\otimes_K B$. Write $T_n=K\langle X_1,\dots,X_n\rangle$.

* [`problem32_hypersurface`](LocalPerfectoid/Desc32Principal.lean) covers $B=T_n/(f)$ with any $n$ and any $f$, in both characteristics. This includes nonreduced hypersurfaces. [`problem32_one_variable`](LocalPerfectoid/Desc32Principal.lean) treats every ideal for $n=1$. The [intrinsic affinoid versions](LocalPerfectoid/Desc32Affinoid.lean) start with a surjective algebra map.
* [`problem32_all_finite`](LocalPerfectoid/Quot32AllFinite.lean) covers every finite-dimensional algebra over any perfectoid field. The same file handles split finite projective nilpotent thickenings of hypersurfaces.
* [TensorLean.md](notes/TensorLean.md) records the other verified families, including rational charts, squarefree monomial quotients in characteristic $p$, and all ideals when the left factor is strongly noetherian.

**General affinoid quotients.** The [inductive proof](notes/Problem32Induction.md) treats arbitrary $B=T_n/J$ on paper. The full induction is still missing in Lean. The [chart comparison](LocalPerfectoid/Quot32.lean), [quotient descent](LocalPerfectoid/Desc32Transfer.lean), [algebraic induction lemma](LocalPerfectoid/Desc32Tor.lean) and [reduction to prime ideals](LocalPerfectoid/Desc32Oka.lean) are checked. The remaining step is to prove strict injectivity for the operator $t-H$ on finite modules over successive rational charts and carry out the simultaneous induction. The [scalar estimate](LocalPerfectoid/Taylor32Disc.lean) by itself settles only the one-equation case.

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
#check problem3
#check problem12_cont
#check LocalPerfectoid.NonTate.problem10_pair
#check problem21_space
#check problem22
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

The [clean build](verification.log) and [axiom audit](Audit.lean) check all 194 modules in the main Lean project, including the umbrella import. There are 3,349 declarations, of which 2,484 are theorem declarations including generated ones. The audit rejects project axioms and transitive dependencies outside `propext`, `Classical.choice` and `Quot.sound`. It inspects declarations by their originating module. Problem 7 has [its own check](Problem7/README.md).

Run the following command after building. It uses one temporary export file at a time.

```bash
bash replay.sh
```

The replay uses separate exports for the main batch and a supplement. Nanoda verifies the dependency closures under the same three-axiom policy. The counts overlap. The last column records the result from `leanchecker-paranoid --from-export`.

| Configuration | Selected roots | Nanoda declarations | Lean kernel |
| --- | ---: | ---: | --- |
| [Main](nanoda.json) | 132 | [82,493](nanoda.log) | [Accepted](paranoid.log) |
| [Supplement](supplement.json) | 9 | [70,115](supplement-nanoda.log) | [Accepted](supplement-paranoid.log) |

The main batch was exported before adding the six modules for Problem 10 and the additional affinoid, prime-ideal and algebraic induction lemmas for Problem 32. Those extensions are included in the supplement and in the clean build. The 132 main roots use unchanged proof sources. Reproducing either export can change the order of declarations.

| Temporary export | Bytes | SHA-256 |
| --- | ---: | --- |
| Main | 836,411,209 | `336fb60e95e80810dc1298a5aea21f5c84f8e3218131bbdffe7190145d9956de` |
| Supplement | 641,269,037 | `f89f3ebba7d08d19d49f66512f278afd247bb8842f3cbb1b91fc90edc2ee3615` |

[SHA256SUMS](SHA256SUMS) covers all tracked regular files except itself. The Problem 7 submodule is pinned by its Git commit and [REVISION](Problem7/REVISION). The [audit script](Problem7/audit.sh) compares these identifiers with the checked-out submodule.

The adapted portions of Tau Ceti’s Laurent gluing proofs in [NilSheafyExact.lean](LocalPerfectoid/NilSheafyExact.lean) and [NilSheafyTransfer.lean](LocalPerfectoid/NilSheafyTransfer.lean) retain their original notices. See [LICENSE-TauCeti](LICENSE-TauCeti).
