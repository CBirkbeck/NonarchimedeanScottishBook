# Perfectoid rings and the Nonarchimedean Scottish Book

This Lean 4 project uses [Tau Ceti](https://github.com/TauCetiProject/TauCeti) and Mathlib. The numbering follows [Kedlaya’s list](https://scripts.mit.edu/~kedlaya/wiki/index.php?title=The_Nonarchimedean_Scottish_Book). The [research notes](notes/ScottishBookNotes.pdf) contain further proposed arguments. The tables below distinguish the Lean theorems from the unverified parts of those arguments.

## Unconditional results

| Problem | Lean entry point | Scope |
| --- | --- | --- |
| 2 | [`uniform_counterexample`](LocalPerfectoid/ScottishBook.lean) and [`solution`](LocalPerfectoid/Solution.lean) | In every prime characteristic, a complete Hausdorff uniform Tate domain fails to be perfectoid at any prime. Eight rational opens cover its nonempty spectrum. Their completed rational localisations are perfectoid for every pair of definition. Each nonempty restriction is isomorphic as a pre-adic space to a perfectoid affinoid model. |
| 2 | [`problem2_sheafy`, `problem2_stably_uniform`](LocalPerfectoid/StableDescent.lean) | In characteristic $p$, perfectoidness descends along a rational cover if the presentation presheaf is a sheaf. Stable uniformity suffices. The [counterexample](LocalPerfectoid/Descent.lean) fails both extra hypotheses. |
| 22 | [`problem22`](LocalPerfectoid/FinitePreservation.lean) | For a continuous map $f:A\to B$ of perfectoid Tate rings at the same prime, $f$ is module finite if and only if $f^\flat$ is module finite. This includes mixed characteristic. There is no assumption of flatness, a common ground field or finite presentation. |
| 28 and 24 | [`problem28`](LocalPerfectoid/Problem28.lean), [`problem28_Cp` and `problem28_over`](LocalPerfectoid/MixedResults.lean) | In every prime characteristic and also over each $\mathbf C_p$, a perfectoid Tate domain has a nonzero element whose multiplication is an isometry with closed image. The element dies on a nonempty rational open. The corresponding completed rational localisation is nonzero and nonflat for every pair of definition. |
| 34, finite case | [`problem34_finite_reduced`](LocalPerfectoid/ReducedFibres.lean) | A module-finite extension between complete Hausdorff Tate rings of characteristic $p$, with perfectoid base and uniform target, is perfectoid if the algebraic fibres at maximal supports are reduced. |

For **Problem 2**, see the [precise convention about the presheaf](SCOPE.md), the [construction](PROOF.md) and the [formal statement](LocalPerfectoid/Problem.lean). The comparison with the sheafified functor in the Kedlaya–Liu convention is explained in prose. Lean proves the statement about the original pre-adic space and its rational restrictions.

For **Problem 22**, the [direct proof](notes/Problem22Lean.md) gives the bounded-family criterion and the argument with sharp and its additive error that the Lean code actually uses. The [tilt](LocalPerfectoid/FinitePreservation.lean) is Tau Ceti’s `uniformTilt.map`. Finiteness is `RingHom.Finite` on each side.

For **Problems 28 and 24**, the formal model is the outer comparison ring. The smaller two-variable presentation in the notes is a separate proposal. The characteristic-$p$ result additionally asserts stable uniformity and sheafiness of the source and perfectoidness of the localisation. The [mixed-characteristic predicate](LocalPerfectoid/MixedVanishing.lean) specifies the isometric embedding of the coefficient field.

## Partial results and remaining steps

| Problem | Verified | Still needed for the proposed argument |
| --- | --- | --- |
| 2 over $\mathbf C_p$ | [Mixed model and both perfectoid comparison rings](LocalPerfectoid/MixedBase.lean), [obstruction](LocalPerfectoid/MixedObstruction.lean), eight rational charts and factorisations. [`problem2_mixed_of_stability`](LocalPerfectoid/MixedResults.lean) states the resulting implication. | Its hypothesis `RationalPerfectoidStability p` asks for perfectoidness of completed rational localisations of the specified characteristic-zero perfectoid domains. This input is unproved here. The construction concerns uniformity alone. The stably uniform mixed-characteristic question remains separate. |
| 4, 6, 21 and 34 | [`Fibres.gauss_example`](LocalPerfectoid/Fibres.lean) in every odd prime characteristic. It includes the nonperfectoid uniform domain over a perfectoid base, perfectoid charts where the parameter is invertible, a perfect-residue-field criterion and failure of a module splitting. | Verify stable uniformity at the origin and compute the completed adic fibres. Identify the resulting spaces and maps in each geometric question. |
| 32 | [Translation, approximation and exactness](LocalPerfectoid/Translation.lean), including closed shifts and quotient Laurent sequences. | Realise the analytic translations and quotient charts and prove the global sheaf descent step. |
| 35 | [Bounded-product topology and obstruction](LocalPerfectoid/Obstruction.lean) for continuous lifts of the projections. | Instantiate the analytic curves and derive the lifts from the hypotheses on spectra and completed residue fields. |
| 40 | [Topological inverse systems](LocalPerfectoid/Tower.lean), eventual constancy on fibres, clopen and density obstructions. | Construct the adic tower and prove the tilde-limit and projective-line comparisons. |

The partial results are ordinary Lean theorems. Their hypotheses appear in their types. An axiom audit alone cannot tell whether a theorem has the full hypotheses and conclusion of a problem.

## Inspect the statements

```lean
import LocalPerfectoid
open LocalPerfectoid.ScottishBook
#print UniformCounterexample
#print StrictVanishing
#print StrictVanishingOver
#check problem2_stably_uniform
#check problem22
#check problem28_Cp
#check problem34_finite_reduced
#print RationalPerfectoidStability
#check problem2_mixed_of_stability
#print axioms problem22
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

The [clean project build and axiom audit](verification.log) checked 1,434 declarations across 63 project modules, including 1,015 theorem declarations with generated declarations counted. [Audit.lean](Audit.lean) rejects any axiom declared by a project module and any transitive dependency on an axiom outside `propext`, `Classical.choice` and `Quot.sound`.

After building, run the following command with at least 700 MiB of temporary space for the export.

```bash
bash replay.sh
```

The script exports the 54 results listed in [nanoda.json](nanoda.json) and their dependencies. [Nanoda](nanoda.log) checked 72,834 declarations under the same three-axiom policy. The [paranoid replay](paranoid.log) checks the export with the Lean kernel via `leanchecker-paranoid --from-export`. The export included the conditional theorems with their hypotheses intact.

[SHA256SUMS](SHA256SUMS) covers the tracked files other than the checksum list itself. The temporary export is omitted. In this run it had 655,425,873 bytes and SHA-256 digest `36002bce299256420bcb1ee2d5e94d8ca6d3e5bc89f10355c7c0e7843ed1f587`. Export order can vary between environments.
