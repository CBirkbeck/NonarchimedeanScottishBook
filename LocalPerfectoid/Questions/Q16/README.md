# Problem 16 — Compact supports and quotient criteria

Lean gives necessary and sufficient conditions for the orbit sheaf to be a diamond and for a categorical quotient to exist, for arbitrary group actions on the affinoid perfectoid pro-étale and v-sites. The first uses local orbit representatives and the second uses coherent evaluations. Both tests use Mathlib colimits. A separate criterion characterizes the least invariant kernel on a fixed atlas. The twisted involutions exhibit failure of existence and distinguish the two tests.

[The joint criteria](GroupCriteria.lean) use the actual sheaf colimit and the existence of a colimit in the full subcategory of diamonds. [The least kernel test](LeastFixed.lean) works on any fixed atlas and gives an additional characterization for quotients epic in ambient sheaves.

For any group acting on a diamond on the affinoid perfectoid pro-étale or v-site, [the sheaf test](OrbitCriterion.lean) uses local representatives up to translation and their pairwise relations. [The categorical test](OrbitColimit.lean) asks for charts covering coherent choices of values for all invariant maps into diamonds. Both are equivalences. The latter proves existence of the Mathlib colimit in the full subcategory, without assuming that its projection is epic in ambient sheaves. These are site criteria. They do not establish a comparison with a larger site or a test only on ordinary opens.

The sheaf quotient of the twisted involution is a diamond exactly when $I$ has a greatest member modulo finite sets. The categorical quotient in diamonds exists exactly when $I^\perp$ does. Both statements hold for the same action on both sites. See [ProCriterion.lean](ProCriterion.lean) and the [proof](../../../notes/review/Problem16.md#extension-through-the-double-orthogonal-on-the-pro-étale-site).

[Original.lean](Original.lean) proves that the pro-étale sheaf quotient is a diamond exactly when the support ideal has a greatest element modulo finite sets. [ProSource.lean](ProSource.lean) constructs a pro-étale atlas of the source.

[Ambient.lean](Ambient.lean) constructs the ambient v-sheaf quotient. [AffFibres.lean](AffFibres.lean) identifies the topology on affinoid perfectoid tests by finite joint surjectivity.

[ProCriteria.lean](ProCriteria.lean) proves the two criteria via pro-étale presentations and the open-chart bound for atlas relations. [Separation.lean](Separation.lean) gives the strict separation example.

[Coequalizer.lean](Coequalizer.lean) proves the categorical criterion using Mathlib coequalizers. [Rows.lean](Rows.lean) gives examples with no coequalizer and with distinct outcomes for the two criteria. See the [definition and comparison](../../../notes/review/Problem16.md#diamond-atlases-and-two-quotient-criteria-in-lean).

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
