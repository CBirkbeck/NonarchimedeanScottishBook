module

public import LocalPerfectoid.Questions.Q40.AdicTowerObstruction
public import LocalPerfectoid.Shared.AdicFibreResults

@[expose] public section
set_option maxHeartbeats 2000000
noncomputable section

namespace LocalPerfectoid.ScottishBook.Tower
open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum
  TauCeti.AdicSpace LocalPerfectoid.Sparse LocalPerfectoid.Fibres CategoryTheory
noncomputable section

/-- Fibrewise positive and globally negative answer for the same tower.
The fibre square is a pullback in adic spaces. Each transition on the
chosen pullback is the identity, the base change of the identity. -/
def IdentityTowerCounterexample (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ (R : Type) (_ : NormedCommRing R) (_ : IsDomain R) (_ : CharP R p)
    (_ : IsUltrametricDist R) (_ : CompleteSpace R) (_ : IsTateRing R)
    (S : Type) (_ : NormedCommRing S) (_ : IsDomain S) (_ : CharP S p)
    (_ : IsUltrametricDist S) (_ : CompleteSpace S) (_ : IsTateRing S)
    (hR : IsSheafyForEveryPresentation (Pair.powerBounded R).plus)
    (hS : IsSheafyForEveryPresentation (Pair.powerBounded S).plus)
    (u : Pair.Hom (Pair.powerBounded R) (Pair.powerBounded S)),
    IsPerfectoidTateRing p R ∧ PerfectoidAtlas (ofPair (Pair.powerBounded R) hR).obj ∧
    IsStablyUniform S ∧ Isometry u.toRingHom ∧
    (∀ x : spa (Pair.powerBounded R).plus,
      letI := (isAnalyticPoint_of_isTateRing x.val).isTateRing_residueFieldCompletion
        ((mem_spa_iff _ _).mp x.property).1
      ∃ (E : Type) (_ : CommRing E) (_ : UniformSpace E) (_ : IsUniformAddGroup E)
        (_ : IsTopologicalRing E) (_ : IsTateRing E) (_ : CompleteSpace E) (_ : T2Space E)
        (W : Pair E) (a : Pair.Hom (Pair.powerBounded S) W)
        (j : Pair.Hom (residueFieldCompletionPair x.val) W)
        (hW : IsSheafyForEveryPresentation W.plus)
        (hH : IsSheafyForEveryPresentation (residueFieldCompletionPair x.val).plus),
        IsPullback (comapOfPair hS hW a) (comapOfPair hH hW j)
          (comapOfPair hR hS u)
          (comapOfPair hR hH (residueFieldCompletionHom (Pair.powerBounded R) x)) ∧
        IsPerfectoidTateRing p E ∧ PerfectoidAtlas (ofPair W hW).obj ∧
        HasPerfectoidIdentityLimit (ofPair W hW)) ∧
    ¬ HasPerfectoidIdentityLimit (ofPair (Pair.powerBounded S) hS)

end
end LocalPerfectoid.ScottishBook.Tower
end
