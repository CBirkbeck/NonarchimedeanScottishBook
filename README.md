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
| 4 | [`problem4_three`](LocalPerfectoid/FibreStableOpen.lean) | There exists a nonperfectoid stably uniform sheafy Tate domain with a proper dense principal Zariski open covered by perfectoid affinoids. |
| 6 | [`problem6_and_21_three`](LocalPerfectoid/FibreStableResults.lean) | There exists a stably uniform Tate domain which is not sousperfectoid. Even a scalar-compatible retraction without additivity or continuity is impossible. |
| 21 | [Field test](LocalPerfectoid/FibreStableResults.lean), [`problem21_ring` and `problem21_space`](LocalPerfectoid/ResidueCriterion.lean) | All completed residue fields can be perfectoid on a stably uniform nonperfectoid domain. In characteristic $p$, simultaneous approximation of their roots at one fixed precision gives an exact criterion for complete uniform Tate rings, and for the space when sheafy. The suggested finite étale tower case is separate. |
| 22 | [`problem22`](LocalPerfectoid/FinitePreservation.lean) | A continuous map of perfectoid Tate rings at a common prime is module finite iff its tilt is module finite. See the [direct proof](notes/Problem22Lean.md). |
| 24 and 28 | [`problem28`](LocalPerfectoid/Problem28.lean), [`problem28_stable_Cp`](LocalPerfectoid/MixedSpace.lean) | Multiplication by a nonzero element of a perfectoid Tate domain is an isometry with closed image. The element dies on a nonempty rational open. The completed rational localisation is nonzero and nonflat. The examples exist in every prime characteristic and over each $\mathbf C_p$. |
| 34 | [`problem34_three`](LocalPerfectoid/AdicFibreResults.lean), [`problem34_nonfinite_three` and `problem34_finite`](LocalPerfectoid/FiniteAdicFibres.lean) | An affinoid perfectoid base and perfectoid completed fibres do not suffice, even with a stably uniform affinoid total space. The morphism is not finite. The completed fibre criterion holds for finite maps in characteristic $p$ under the stated uniformity assumptions. |
| 35 | [`problem35`](LocalPerfectoid/Problem35.lean) | A complete Hausdorff uniform Tate pair admits no map to a stably uniform pair inducing a bijection on spectra and isomorphisms of completed residue fields. [Proof by glued discs](notes/Problem35Lean.md). |
| 40 | [`Tower.problem40_three`](LocalPerfectoid/AdicTowerResults.lean) | The identity tower on the example for 34 has perfectoid tilde-limits on every fibre and no perfectoid tilde-limit globally. The proof checks both topology and [density from the ring colimit](LocalPerfectoid/AdicTowerRingImage.lean). |

The examples for 4, 6, 21, 34 and 40 work for every odd prime. For 34 and 40 the fibre means a categorical pullback in adic spaces along the spectrum of the completed residue field with the valuation ring at the given point, including higher ranks. Under this convention 34 contradicts the proposer’s affinoid comment as written. See the [fibre and tower argument](notes/AdicFibresLean.md). The identity tower addresses the general question in 40. The motivating abelian-variety example has additional structure.

## Problem 32

The question asks whether $A\widehat\otimes_K B$ is sheafy for every perfectoid $K$-algebra $A$ and every affinoid $K$-algebra $B$. **The general theorem for $B=K\langle T_1,\dots,T_n\rangle/J$ is missing.** [TensorLean.md](notes/TensorLean.md) explains the following verified cases.

* In all characteristics, Lean proves stable uniformity and sheafiness for [polydiscs](LocalPerfectoid/AnalyticTranslationMixed.lean) and [their rational subdomains](LocalPerfectoid/AnalyticTranslationDomains.lean).
* In characteristic $p$ the proof covers [squarefree monomial quotients](LocalPerfectoid/AnalyticTranslationMonomial.lean) and [a family of hypersurfaces](LocalPerfectoid/AnalyticTranslationSemistable.lean), including $X_0\cdots X_n=a$.
* [NilResults.lean](LocalPerfectoid/NilResults.lean) handles split finite projective nilpotent thickenings of polydiscs in all characteristics. It also proves sheafiness for every finite $B$ over algebraically closed $K$, without reducedness, and for a finite local $B$ with residue field $K$ over a general complete $K$.
* [AnalyticTranslationField.lean](LocalPerfectoid/AnalyticTranslationField.lean) covers arbitrary $J$ for a strongly noetherian left factor, including a complete extension field.

The proposed general argument needs flatness of the map from the ground-field Tate algebra to the section ring on every rational chart of the extended polydisc, and closedness of the extended ideals. [Translation.lean](LocalPerfectoid/Translation.lean) supplies operator and exactness lemmas. The construction and gluing of the required local solutions over arbitrary charts remain unverified. The last part of the PDF is a proposed proof for review.

## Inspect the statements

```lean
import LocalPerfectoid
open LocalPerfectoid.ScottishBook
#print LocalPerfectoid.Statement
#print MixedObstructionOver
#print NoStableReplacement
#print NonfiniteFibreCounterexample
#print Tower.IdentityTowerCounterexample
#check problem21_space
#check problem22
#check problem32_thickened_polydisc
#check problem32_finite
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

The [clean build](verification.log) and [axiom audit](Audit.lean) check all 159 project modules, including the umbrella import. There are 2,846 declarations, of which 2,105 are theorem declarations including generated ones. The audit rejects project axioms and transitive dependencies outside `propext`, `Classical.choice` and `Quot.sound`. The examples in the audit also check types of selected closed propositions.

After building, run the following command with at least 1 GiB of temporary space for the export.

```bash
bash replay.sh
```

The replay exports the 113 roots in [nanoda.json](nanoda.json) and their dependencies. [Nanoda](nanoda.log) verified 78,982 declarations under the same three-axiom policy. The [paranoid replay](paranoid.log) uses `leanchecker-paranoid --from-export` to check the export with the Lean kernel.

[SHA256SUMS](SHA256SUMS) covers all tracked files except the checksum list itself. The temporary export was 781,950,263 bytes with SHA-256 digest `1b0782fe9f1d4d81c101a08ac1b6db6abf2ac1fe5b86b1d4347ed39344fdc679`. Export order can vary between environments.

The adapted portions of Tau Ceti’s Laurent gluing proofs in [NilSheafyExact.lean](LocalPerfectoid/NilSheafyExact.lean) and [NilSheafyTransfer.lean](LocalPerfectoid/NilSheafyTransfer.lean) retain their original notices. See [LICENSE-TauCeti](LICENSE-TauCeti).
