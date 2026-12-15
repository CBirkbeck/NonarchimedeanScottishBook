# Problem 16 — Compact supports and quotient criteria

Lean constructs the twisted involution on a quasi-compact, non-quasi-separated analytic adic space covered by two affinoid perfectoids. It computes the categorical quotient for arbitrary adic targets and the ambient coequalizer in v-sheaves on affinoid perfectoid tests. The equalizer obstruction and abstract criteria are verified. The full diamond comparison remains.

[Ambient.lean](Ambient.lean) constructs the ambient v-sheaf quotient. [AffFibres.lean](AffFibres.lean) identifies the topology on affinoid perfectoid tests by finite joint surjectivity.

See the [proof guide](../../../notes/SevenQuestions.md) for the hypotheses and the remaining steps.

## The adic quotient

[ProfiniteChart.lean](ProfiniteChart.lean) realizes a profinite space $T$ by the affinoid perfectoid with ring $C(T,F)$ over a perfectoid field $F$ of characteristic $p$. Its adic spectrum with all power-bounded functions integral is homeomorphic to $T$. Morphisms over the base point correspond to continuous maps. [OpenGlue.lean](OpenGlue.lean) constructs the binary gluing as both a pushout and a pullback of adic spaces. It also computes the agreement ideal for the **clopen** probes.

[Twisted.lean](Twisted.lean) constructs the involution of the [two-sheet example](https://github.com/CBirkbeck/NonarchimedeanScottishBook/blob/64e11e0b3169ff7e26139a4111f6385aff1c42cc/notes/review/Problem16Advance.md) and proves the invariant mapping property. [Probes.lean](Probes.lean) proves joint detection of morphisms out of the profinite chart by the field-valued probes, for arbitrary adic targets. [AdicQuotient.lean](AdicQuotient.lean) proves `ScottishSixteen.Twisted.adic_result`. The quotient in adic spaces exists for every proper support ideal. The proposed diamond criteria use **closed** probes containing the full remainder and a larger target category.

## Challenge and solution

- [Challenge.lean](Challenge.lean) states the exact target as a proposition, without importing this question's final proof module.
- [Solution.lean](Solution.lean) imports the existing proofs and checks the target using the declarations below.

- `ScottishBook.Question16.solution`

The challenge may use shared definitions and supporting lemmas. It is an explicit target, not a separate Mathlib-only development or a Comparator certificate. The import-closure check verifies that the corresponding final proof module is absent from the challenge's dependencies.

## Proof code

- [Quotient.lean](Quotient.lean)
- [SixteenAdvance.lean](SixteenAdvance.lean)
- [SixteenNextDescent.lean](SixteenNextDescent.lean)
- [SixteenMain.lean](SixteenMain.lean)

This folder contains 4 relocated question-specific proof modules. Reused dependencies remain in [Shared](../../Shared/README.md); they are not duplicated. The [layout manifest](../../../layout-manifest.json) records every old and new source path. Existing theorem names are unchanged.

From the repository root, build this question with:

```bash
lake build LocalPerfectoid.Questions.Q16.Solution
```

The main `bash verify.sh` command builds all main-project questions and runs the module-origin axiom audit.

[All forty questions](../README.md) · [Statement scope](../../../STATEMENTS.md) · [Original Problem 16](https://scripts.mit.edu/~kedlaya/wiki/index.php?title=The_Nonarchimedean_Scottish_Book#Problem_16)
