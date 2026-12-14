module

public import TauCeti.AlgebraicGeometry.AdicSpace.ResidueField.Completion
public import TauCeti.RingTheory.Huber.StableUniform

/-!
# Problem 35: obstruction to a stably uniform replacement

There is a complete Hausdorff uniform Tate ring `A` with a Huber pair `P`
which admits no morphism to a stably uniform Tate Huber pair `Q` satisfying
both conditions written below. The induced map on adic spectra must be a
bijection, and every completed residue field must be preserved by a continuous
ring isomorphism with continuous inverse, compatible with the maps from `A`.

In the formula, `f.spaComap` is the usual contravariant map on spectra and
`(residueFieldValuation x.val).Completion` is the completed valued residue
field at `x`. The last equality is the compatibility condition; an arbitrary
abstract isomorphism of residue fields would not suffice. The target ring may
lie in any universe `u`; it is not assumed complete or Hausdorff.

## The problem as posed

Problem 35 of Kedlaya's *Nonarchimedean Scottish Book*, proposed by Kiran
Kedlaya, 29 October 2020 (wording lightly edited):

Let `(A, A⁺)` be a Tate Huber pair. Is there always a map to a stably uniform
Huber pair `(B, B⁺)` inducing a homeomorphism of adic spectra and isomorphisms
of completed residue fields?

## What was known before

Kedlaya notes that one can construct a specific pair from `(A, A⁺)` which must
be `(B, B⁺)` if the latter exists, and suggests using it to look for a
counterexample. We found no earlier answer.

These are earlier results and comments, not claims of this file. Sources and
search limits are in `LocalPerfectoid/Questions/README.md`.
-/

@[expose] public section
noncomputable section

universe u
open TauCeti.Huber TauCeti.ValuationSpectrum

namespace ScottishBook.Question35

def Statement : Prop :=
  ∃ (A : Type) (_ : CommRing A) (_ : UniformSpace A) (_ : IsUniformAddGroup A)
      (_ : IsTopologicalRing A) (_ : IsTateRing A) (_ : CompleteSpace A)
      (_ : T2Space A) (P : Pair A), IsUniform A ∧
      ∀ (B : Type u) [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]
        [IsTateRing B] [IsStablyUniform B] (Q : Pair B) (f : P.Hom Q),
        Function.Bijective f.spaComap →
        (∀ y : spa Q.plus,
          ∃ e : (residueFieldValuation (f.spaComap y).val).Completion ≃+*
              (residueFieldValuation y.val).Completion,
            Continuous e ∧ Continuous e.symm ∧
            ∀ a, e (residueFieldCompletionMap (f.spaComap y).val a) =
              residueFieldCompletionMap y.val (f.toRingHom a)) →
        False

end ScottishBook.Question35
end
