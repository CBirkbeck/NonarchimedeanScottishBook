# Problem 11 — Base change of a classical rigid open immersion

[problem11_rigid](RigidExtension.lean) constructs separated classical rigid spaces and an open immersion whose scalar extension fails to be open. The [category](RigidSpace.lean) uses sheaves with representable open atlases on the entire strict affinoid site. The [extension property](RigidAffineBase.lean) is natural in the rigid target. See [§§11–12](../../../notes/Problem11Lean.md) for the comparison with the pasted spaces.

The proof starts with a separated Laurent atlas and tests on affinoids. The [strong site comparison](StrongSite.lean) identifies this test with the covering predicate in Tau Ceti’s classical strong G-topology. The [sheaf comparison](SheafUnion.lean) proves equivalence to representability of the union by a strong open and to unique gluing for every sheaf of sets. Lean now constructs the [pasted G-topology](Paste.lean), proves the counterexample for [its inclusion](OpenEmbedding.lean), and glues [ring sections](Sections.lean) into [a sheaf](PastedSheaf.lean) for every ambient sheaf of rings. The [associated analytic sheaf](AnalyticSheaf.lean) now gives a concrete instance with a natural morphism on sections and [finite affinoid representatives](AffinoidSections.lean). See [§§7–8 of the proof note](../../../notes/Problem11Lean.md) for the scope of this comparison.

## Rational charts

[Pullback.lean](Pullback.lean) and [Clopen.lean](Clopen.lean) show that any affinoid subdomain is clopen after restriction to finitely many rational charts covering the subdomain. [Approx.lean](Approx.lean) deduces the Gerritzen–Grauert theorem. Every affinoid subdomain is a finite union of ambient rational domains, including over nonreduced algebras. See [the argument](../../../notes/Problem11Lean.md#9-rational-charts-for-an-arbitrary-affinoid-subdomain).

## Tate gluing

[Standard.lean](Standard.lean) and [Refinement.lean](Refinement.lean) prove the sheaf property for the original coordinate algebras on the weak site. `Analytic.bijective_fromCoordinates` identifies them with the sections of the associated analytic sheaf, naturally under restriction. This works for every finite affinoid cover and includes nonreduced algebras. The [proof](../../../notes/Problem11Lean.md#10-tate-gluing-and-the-comparison-on-all-affinoids) uses two stages of standard covers.

## Challenge and solution

- [Challenge.lean](Challenge.lean) states the exact target as a proposition, without importing this question's final proof module.
- [Solution.lean](Solution.lean) imports the existing proofs and checks the target using the declarations below.

- `ScottishBook.Question11.solution`

The challenge may use shared definitions and supporting lemmas. It is an explicit target, not a separate Mathlib-only development or a Comparator certificate. The import-closure check verifies that the corresponding final proof module is absent from the challenge's dependencies.

## Proof code

- [ElevenMain.lean](ElevenMain.lean)
- [StrongSite.lean](StrongSite.lean)
- [SheafUnion.lean](SheafUnion.lean)
- [OpenEmbedding.lean](OpenEmbedding.lean)
- [PastedSheaf.lean](PastedSheaf.lean)
- [AnalyticSheaf.lean](AnalyticSheaf.lean)
- [AffinoidSections.lean](AffinoidSections.lean)

This folder contains 12 relocated question-specific proof modules. Reused dependencies remain in [Shared](../../Shared/README.md); they are not duplicated. The [layout manifest](../../../layout-manifest.json) records every old and new source path. Existing theorem names are unchanged.

From the repository root, build this question with:

```bash
lake build LocalPerfectoid.Questions.Q11.Solution
```

The main `bash verify.sh` command builds all main-project questions and runs the module-origin axiom audit.

[All forty questions](../README.md) · [Statement scope](../../../STATEMENTS.md) · [Original Problem 11](https://scripts.mit.edu/~kedlaya/wiki/index.php?title=The_Nonarchimedean_Scottish_Book#Problem_11)
