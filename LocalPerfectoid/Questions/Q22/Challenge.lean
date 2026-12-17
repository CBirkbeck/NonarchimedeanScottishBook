module

public import Mathlib.RingTheory.RingHom.Finite
public import TauCeti.RingTheory.Perfectoid.UniformTilt.Tate

/-!
# Problem 22: module finiteness before and after tilting

For a continuous unital ring map `f : A →+* B` between complete Hausdorff
perfectoid Tate rings at the same prime `p`, the target states that `B` is a
finite `A`-module exactly when its tilt is a finite module over the tilt of `A`.
Here `f.Finite` is module finiteness, not finiteness of the underlying set.

`uniformTilt p A` is Tau Ceti's usual tilt: compatible sequences with successive
`p`-th powers equal, with coordinatewise multiplication and the limiting
addition law. `uniformTilt.map f hf` applies `f` to each coordinate. The `letI`
clauses below supply uniformity and topological nilpotence of `p` from the
perfectoid hypotheses, making the induced map precise. No common coefficient
field or flatness assumption is imposed. This statement concerns Tate rings;
an integral-perfectoid analogue is outside its scope.

## The problem as posed

Problem 22 of Kedlaya's *Nonarchimedean Scottish Book*, proposed by Kiran
Kedlaya, 28 April 2016 (wording lightly edited):

Let `f: A → B` be a morphism of perfectoid rings corresponding to a morphism
`g: R → S` of perfect rings. Is `f` finite if and only if `g` is finite?

## What was known before

The equivalence holds with "finite étale" (almost purity) or "surjective"
(Kedlaya–Liu I, arXiv:1301.0792; Kedlaya–Liu II, arXiv:1602.06899) in place of
"finite". Ishiro–Nakazato–Shimomoto (arXiv:2203.16400), Proposition 3.42, prove
a related result for the transition maps of perfectoid towers.

These are earlier results and comments, not claims of this file. Sources and
search limits are in `LocalPerfectoid/Questions/README.md`.
-/

@[expose] public section
noncomputable section

universe u v
open TauCeti.Huber TauCeti.Perfectoid TauCeti.Perfectoid.uniformTilt

namespace ScottishBook.Question22

def Statement : Prop :=
  ∀ {A : Type u} {B : Type v} [CommRing A] [CommRing B]
      [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A]
      [CompleteSpace A] [T2Space A]
      [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B] [IsTateRing B]
      [CompleteSpace B] [T2Space B]
      (p : ℕ) [_hp : Fact p.Prime]
      [IsPerfectoidTateRing p A] [IsPerfectoidTateRing p B] (f : A →+* B) (hf : Continuous f),
    letI := IsPerfectoidTateRing.isUniform p (R := A)
    letI := IsPerfectoidTateRing.isUniform p (R := B)
    letI : Fact (IsTopologicallyNilpotent (p : A)) :=
      ⟨IsPerfectoidTateRing.isTopologicallyNilpotent_natCast p⟩
    letI : Fact (IsTopologicallyNilpotent (p : B)) :=
      ⟨IsPerfectoidTateRing.isTopologicallyNilpotent_natCast p⟩
    f.Finite ↔ (uniformTilt.map (p := p) f hf).Finite

end ScottishBook.Question22
end
