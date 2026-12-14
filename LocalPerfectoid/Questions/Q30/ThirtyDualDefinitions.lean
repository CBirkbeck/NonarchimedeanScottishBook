module

public import LocalPerfectoid.Questions.Q30.ThirtyStalk
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.NormedField
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Comap
public import TauCeti.RingTheory.Huber.Normed
public import Mathlib.Topology.Instances.TrivSqZeroExt

@[expose] public section
set_option maxHeartbeats 2000000
noncomputable section

namespace ScottishThirty
open TauCeti TauCeti.ValuationSpectrum TauCeti.Huber Filter Topology
noncomputable section
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [IsTateRing A] {Ap : Subring A} (hAp : ∀ ⦃a⦄, a ∈ Ap → IsPowerBounded a)

def point (ρ : A →+* K) (hρ : Continuous ρ) : spa Ap :=
  ⟨ValuationSpectrum.comap ρ (normSpaPoint K).val,
    comap_mem_spa hρ (fun _ ha => mem_powerBoundedSubring.mpr
      ((hAp ha).map_of_isTateRing hρ.continuousAt)) (normSpaPoint K).property⟩

end
end ScottishThirty
end
