module
public import LocalPerfectoid.Questions.Q20.RegionModel
public import LocalPerfectoid.Shared.PerfectoidStable

/-! # Perfectoidness of the canonical complete sections -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell.Regions
open TauCeti TauCeti.Huber TauCeti.Huber.PairOfDefinition TauCeti.ValuationSpectrum
open ScottishNine.LaurentTree ScottishNine.Branch CategoryTheory Filter Topology
open scoped TauCeti.TopCommRingCat

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 260000

variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [CompleteSpace A] [T2Space A] [IsTateRing A] {P : PairOfDefinition A}

open LocalPerfectoid.Sparse LocalPerfectoid.ScottishBook.Step TauCeti.Perfectoid

private lemma transport_perfectoid {p : ℕ} {X : TopCommRingCat}
    [IsTateRing X] [CompleteSpace X] [T2Space X]
    {Y : Type} [CommRing Y] [UniformSpace Y] [IsUniformAddGroup Y] [IsTopologicalRing Y]
    [CompleteSpace Y] [T2Space Y] [IsTateRing Y]
    (e : X = TopCommRingCat.of Y) (h : IsPerfectoidTateRing p Y) :
    IsPerfectoidTateRing p X := by
  subst X
  let := TopCommRingCat.uniformSpace (TopCommRingCat.of Y)
  let := TopCommRingCat.isUniformAddGroup (TopCommRingCat.of Y)
  exact ⟨h.isBounded_powerBoundedSubring,h.exists_pseudoUniformizer⟩

variable (p : ℕ) [Fact p.Prime] [IsPerfectoidTateRing p A]

theorem sections_perfectoid (M : P.Presentation) (hM : Admissible M) :
    IsPerfectoidTateRing p (sections M) := by
  let S := Localization.Away M.den
  let h := M.hasDenominatorPower
  let := P.locUniformSpace M.num M.den S h
  have := P.isUniformAddGroup_locUniformSpace M.num M.den S h
  have := P.isTopologicalRing_locUniformSpace M.num M.den S h
  let c : RationalChart A := ⟨M.den,M.num,IsTateRing.eq_top_of_isOpen hM⟩
  have H : IsPerfectoidTateRing p (c.model P) := rational p c P
  have := P.isTateRing_completion_locTopology_of_isTateRing M.num M.den S h
  exact transport_perfectoid (completionLocObj_obj P M.num M.den S h) H

include p in
theorem sections_uniform (M : P.Presentation) (hM : Admissible M) :
    IsUniform (sections M) := by
  have := sections_perfectoid p M hM
  exact IsPerfectoidTateRing.isUniform p

end ScottishTwenty.Shell.Regions
end
