# Local perfectoidness, strict multiplication and nonflat rational localisation

This project proves three existence statements for complete Tate rings in every prime characteristic. It is based on the formulations in [Kedlaya’s Nonarchimedean Scottish Book](https://scripts.mit.edu/~kedlaya/wiki/index.php?title=The_Nonarchimedean_Scottish_Book). The accompanying [notes](notes/ScottishBookNotes.pdf) give the mathematics and further arguments for review. The latter include mixed characteristic and several other questions, outside the scope of the Lean certification.

## Theorems and definitions

- **Problem 28, with the nonflatness in Problem 24.** In [Problem28.lean](LocalPerfectoid/Problem28.lean), the predicate `StrictVanishing p` asks for a complete perfectoid Tate domain of characteristic p, stably uniform and sheafy. Multiplication by a nonzero element is an isometry with closed image. On a nonempty rational open its image is zero. For each pair of definition, the completed rational localisation is nonzero, perfectoid and nonflat over the original ring. The theorem `problem28` proves this joint assertion for every prime. [Nonunit.lean](LocalPerfectoid/Nonunit.lean) and [Kill.lean](LocalPerfectoid/Kill.lean) prove the supporting lemmas. The formal proof uses a larger comparison algebra from the Problem 2 construction. The two-variable presentation in the notes is a separate mathematical argument.
- **Problem 2, uniform rational-cover version.** In [ScottishBook.lean](LocalPerfectoid/ScottishBook.lean), see `HasPerfectoidModel`, `Covered` and `UniformCounterexample`. The theorem `uniform_counterexample` gives a complete Hausdorff uniform Tate domain whose nonempty spectrum has an eight-member rational cover with perfectoid models on the nonempty members. The comparison is an isomorphism in Tau Ceti's category of pre-adic spaces. The original ring is not perfectoid. [Descent.lean](LocalPerfectoid/Descent.lean) proves that this presentation is neither sheafy nor stably uniform.
- [SCOPE.md](SCOPE.md) and [PROOF.md](PROOF.md) explain the equal-characteristic Problem 2 example and the precise convention about the original presheaf. The ring statement is [Problem.lean](LocalPerfectoid/Problem.lean). Its proofs are in [Solution.lean](LocalPerfectoid/Solution.lean) and [Theorem.lean](LocalPerfectoid/Theorem.lean). The stable mixed-characteristic variant is not answered.
- [Audit.lean](Audit.lean) checks the final types and audits the entire project. The six exported theorems consist of three general results and their specialisations at 2. The closed specialisations have no parameters.

```lean
import LocalPerfectoid
open LocalPerfectoid.ScottishBook
#print StrictVanishing
#print UniformCounterexample
#check problem28
#check uniform_counterexample
#print axioms problem28_two
#print axioms uniform_counterexample_two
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

## Independent checks

After the build, run `bash replay.sh` with about 600 MiB free for a temporary export. This exports the six theorems with their transitive dependencies. Nanoda checks the export using the explicit three-axiom allowlist in [nanoda.json](nanoda.json), then the pinned toolchain checks it with `leanchecker-paranoid --from-export`.

The [source build and axiom audit](verification.log) check 726 declarations, including 511 theorem declarations, across 36 project modules. The audit rejects any new axiom declared by a project module and any transitive axiom outside `propext`, `Classical.choice` and `Quot.sound`. Nanoda checked 69,657 declarations in the export. See [nanoda.log](nanoda.log) and [paranoid.log](paranoid.log). These checks concern the actual Lean statements and definitions. Interpreting those statements against the published questions is a separate mathematical task.

[SHA256SUMS](SHA256SUMS) covers the packaged files. The generated export is omitted. In this run it had 613,984,472 bytes and SHA-256 digest `8148ef5ae837e968386ba43a463f278b22a2fc691c1b03f3afb5d35cd63dc274`. Export ordering can depend on the environment.
