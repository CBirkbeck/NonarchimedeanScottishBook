module

public import LocalPerfectoid.Shared.FiniteReflection

/-!
# Problem 22: challenge

For continuous maps of complete Hausdorff perfectoid Tate rings at the same prime, module finiteness is preserved and reflected by tilting. An integral-perfectoid analogue is not asserted.

This file states the target without importing this question's solution entry point.
The propositions contain no placeholder proofs.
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
      (p : ℕ) [hp : Fact p.Prime]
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
