module

public import LocalPerfectoid.Shared.AdicFibreUniform
public import LocalPerfectoid.Shared.AdicFibreSpace
public import LocalPerfectoid.Shared.FibreStable

@[expose] public section
set_option maxHeartbeats 2000000
noncomputable section

namespace LocalPerfectoid.Fibres
noncomputable section
open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum
  TauCeti.AdicSpace LocalPerfectoid.Sparse CategoryTheory

def FibreCounterexample (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ (R : Type) (_ : NormedCommRing R) (_ : IsDomain R) (_ : CharP R p)
    (_ : IsUltrametricDist R) (_ : CompleteSpace R) (_ : IsTateRing R)
    (S : Type) (_ : NormedCommRing S) (_ : IsDomain S) (_ : CharP S p)
    (_ : IsUltrametricDist S) (_ : CompleteSpace S) (_ : IsTateRing S)
    (hR : IsSheafyForEveryPresentation (Pair.powerBounded R).plus)
    (hS : IsSheafyForEveryPresentation (Pair.powerBounded S).plus)
    (u : Pair.Hom (Pair.powerBounded R) (Pair.powerBounded S)),
    IsPerfectoidTateRing p R ∧ IsStablyUniform S ∧ IsUniform S ∧ Isometry u.toRingHom ∧
    UniformSections (ofPair (Pair.powerBounded S) hS).obj ∧
    PerfectoidAtlas (ofPair (Pair.powerBounded R) hR).obj ∧
    PerfectFibres p u ∧ AdicPerfectFibres p hR hS u ∧
    (∀ (v : Spv S) (hv : v.IsContinuous),
      letI := (isAnalyticPoint_of_isTateRing v).isTateRing_residueFieldCompletion hv
      IsPerfectoidTateRing p (residueFieldValuation v).Completion) ∧
    ¬ PerfectoidAtlas (ofPair (Pair.powerBounded S) hS).obj

end
end LocalPerfectoid.Fibres
end
