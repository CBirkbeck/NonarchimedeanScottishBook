# Problem 37 — Excellence of a one-variable Tate algebra

The [strongly noetherian example](../Q37/NonreducedCut.lean) answers the follow-up to Problem 7. In characteristic two a uniform sheafy Tate domain with a noetherian ring of definition acquires a nonzero square-zero element on a rational chart. See [the argument](../../../notes/NoetherianVariants.md). The proof uses the coefficient derivations of Problem 37 and runs in the main Lean project. The base in this example fails excellence, so this construction does not decide Problem 37 with a noetherian ring of definition.

**Status:** new counterexample.

An excellent complete strongly noetherian Tate ring can have a nonexcellent one-variable Tate algebra. The field topology in the example is nonuniform; a noetherian ring of definition is not supplied.

[Finite Frobenius](FiniteFrobenius.lean) ascends to and descends from restricted series in any finite number of variables over complete Hausdorff Tate rings of prime characteristic. The Lean proof allows nilpotents and needs neither uniformity nor noetherianity. For strongly noetherian bases the implication for excellence uses Kunz’s theorem in [the notes](../../../notes/NoetherianVariants.md#finite-frobenius-in-problem-37).

[The derivative test](Horizontal.lean) proves that every prime of the one-variable Tate algebra with characteristic-zero residue field which is stable under differentiation is extended from the base. This gives a [positive answer for review](../../../notes/NoetherianVariants.md#horizontal-primes-in-problem-37) for excellent bases of dimension at most one with characteristic-zero generic points and a noetherian ring of definition. The proof also permits field components and components with $F$-finite fraction fields of prime characteristic. For any finite number of variables, [RestrictedRank](RestrictedRank.lean) proves $n\le j+d$ for the Jacobian rank $j$ of a characteristic-zero prime quotient if one nonzero fibre is finite over the closed algebra on $d$ chosen coordinates. The [completed module argument](GenericSpecialization.lean) uses the commutator of a derivation with multiplication. The [minimal component proof](GenericDerivative.lean) also works for nonreduced completions. The [normalization, dimension and regularity comparisons](../../../notes/NoetherianVariants.md#jacobian-rank-and-specialization) are in prose. The general variants with a noetherian ring of definition or a uniform excellent base remain unresolved here.

## Challenge and solution

- [Challenge.lean](Challenge.lean) states the exact target as a proposition, without importing this question's final proof module.
- [Solution.lean](Solution.lean) imports the existing proofs and checks the target using the declarations below.

- `ScottishBook.Question37.solution`

The challenge may use shared definitions and supporting lemmas. It is an explicit target, not a separate Mathlib-only development or a Comparator certificate. The import-closure check verifies that the corresponding final proof module is absent from the challenge's dependencies.

## Proof code

- [ThirtySeven.lean](ThirtySeven.lean)
- [FiniteFrobenius.lean](FiniteFrobenius.lean)
- [Horizontal.lean](Horizontal.lean)
- [GenericDerivative.lean](GenericDerivative.lean)
- [GenericRank.lean](GenericRank.lean)
- [GenericSpecialization.lean](GenericSpecialization.lean)
- [RestrictedRank.lean](RestrictedRank.lean)

This folder contains 16 relocated question-specific proof modules. Reused dependencies remain in [Shared](../../Shared/README.md); they are not duplicated. The [layout manifest](../../../layout-manifest.json) records every old and new source path. Existing theorem names are unchanged.

From the repository root, build this question with:

```bash
lake build LocalPerfectoid.Questions.Q37.Solution
```

The main `bash verify.sh` command builds all main-project questions and runs the module-origin axiom audit.

[All forty questions](../README.md) · [Statement scope](../../../STATEMENTS.md) · [Original Problem 37](https://scripts.mit.edu/~kedlaya/wiki/index.php?title=The_Nonarchimedean_Scottish_Book#Problem_37)
