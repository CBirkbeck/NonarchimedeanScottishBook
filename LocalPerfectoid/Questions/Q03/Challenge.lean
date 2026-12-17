module

public import TauCeti.RingTheory.Huber.Pair.Invariant
public import TauCeti.RingTheory.Perfectoid.Basic

/-!
# Problem 3: finite-group invariants of a perfectoid Tate ring

Let a finite group act on a complete Hausdorff perfectoid Tate ring by continuous
ring automorphisms. The claim is that its fixed ring, with the subspace topology,
is again perfectoid at the same prime. The group order may be divisible by `p`.

`FixedPoints.subring A G` is Mathlib's subring with carrier
`{a : A | ∀ g : G, g • a = a}`. `MulSemiringAction` supplies the ring action and
`ContinuousConstSMul` says each group element acts continuously. The imported
Huber infrastructure supplies the subspace uniformity and Tate-ring structure;
no local invariant-root argument or solution theorem is imported here.
-/

@[expose] public section
noncomputable section
universe u v
open TauCeti TauCeti.Huber TauCeti.Perfectoid

namespace ScottishBook.Question03

/-- The fixed ring of every such finite action is perfectoid. -/
def Statement : Prop :=
  ∀ {A : Type u} [CommRing A] [UniformSpace A] [IsTopologicalRing A] [IsTateRing A]
      (G : Type v) [Group G] [MulSemiringAction G A] [ContinuousConstSMul G A]
      [Finite G] [IsUniformAddGroup A] (p : ℕ) [_hp : Fact p.Prime]
      [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A],
    IsPerfectoidTateRing p (FixedPoints.subring A G)

end ScottishBook.Question03
end
