# Problem 22 — Finiteness under tilting

**Status** — proved for both perfectoid Tate rings and integral perfectoid rings.

For continuous maps of complete Hausdorff perfectoid Tate rings at the same prime, tilting preserves and reflects module finiteness.

For homomorphisms of integral perfectoid rings at the same prime, the original map, its reduction modulo $p$, the tilted map and the induced map on Fontaine rings have the same finite bounds on the number of module generators. A finite family in the tilt generates if and only if its sharps generate in the untilt. See the [integral proof](../../../notes/Problem22Integral.md) for the stronger comparison with arbitrary lifts of zeroth coordinates.

## Challenge and solution

- [Challenge.lean](Challenge.lean) states the Tate target as a proposition. Its imports are independent of the final proof.
- [Solution.lean](Solution.lean) imports both proofs and checks the Tate target.
- `ScottishBook.Question22.solution` proves the Tate challenge.
- `LocalPerfectoid.ScottishBook.problem22_integral_of_nontrivial` proves the integral version for nonzero targets. For the zero target, `problem22_integral_zero` checks surjectivity on the underlying compatible sequences.
- `LocalPerfectoid.ScottishBook.Integral.generates_iff_preTilt` and `generates_fontaineTheta_iff` compare specified generating families.

The challenge may use shared definitions and supporting lemmas. The import-closure check verifies that the corresponding final proof module is absent from the challenge's dependencies.

## Proof code

- [FinitePreservation.lean](FinitePreservation.lean)
- [TiltFinite.lean](TiltFinite.lean)
- [Integral.lean](Integral.lean)
- [FiniteReflection.lean](../../Shared/FiniteReflection.lean)

This folder contains seven relocated proof modules and the integral extension. Reused dependencies remain in [Shared](../../Shared/README.md). The [layout manifest](../../../layout-manifest.json) records every old and new source path. Existing theorem names are unchanged.

To build this question, run the following command from the repository root.

```bash
lake build LocalPerfectoid.Questions.Q22.Solution
```

The main `bash verify.sh` command builds all main-project questions and runs the module-origin axiom audit.

[All forty questions](../README.md) · [Statement scope](../../../STATEMENTS.md) · [Original Problem 22](https://scripts.mit.edu/~kedlaya/wiki/index.php?title=The_Nonarchimedean_Scottish_Book#Problem_22)
