module
public import LocalPerfectoid.Questions.Q25.Stage

/-! # Recovering uniformity from boundedness of finite-level sections -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace UniformSpace
open ScottishBook.Question26 LocalPerfectoid.Sparse LocalPerfectoid.ScottishBook.Step
open Huber.PairOfDefinition Model Local

set_option maxHeartbeats 1800000

variable {B : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B]
    (S : Pair B) (hS : IsSheafyForEveryPresentation S.plus)
    (Q : PairOfDefinition B) (hQ : Q.ringOfDefinition ≤ S.plus)


open CategoryTheory Opposite

variable {X Y Z : PreAdicSpace.{0}} {F : X ⟶ X} (T : PathCone F Y)
    (w : aff S Q hQ ⟶ Y)

local notation "M" => pathsOf S Q hQ T w
local notation "D" => T.levelValues S Q hQ w
local notation "φ" => stageMap S Q hQ T w

/-- Values of finite-level sections bounded by one at all paths, tested on X. -/
def smallImages : Set B :=
  {x | ∃ (r : Stage X M) (a : r.Sec), φ r a = x ∧
    ∀ z ∈ M, ∀ h : z.val r.i ∈ r.U, vleAt X r.U a 1 (z.val r.i) h}

/-- The unit inequality at all adic points selects the specified plus ring. -/
theorem smallImages_eq : smallImages S Q hQ T w = D ∩ S.plus := by
  ext x
  constructor
  · rintro ⟨r,a,rfl,ha⟩
    refine ⟨stage_mem S Q hQ T w r a,?_⟩
    have := S.isRingOfIntegralElements.isIntegrallyClosedIn
    apply mem_of_forall_vle_one S.isRingOfIntegralElements.isOpen
    intro v hv
    rw [←valuation_le_iff,←map_one (φ r)]
    exact (path_vle S Q hQ T w r.i r.U (on_stage S Q hQ T w r)
      a 1 ⟨v,hv⟩).mpr (ha _ ⟨⟨v,hv⟩,rfl⟩ _)
  rintro ⟨hx,h⟩
  obtain ⟨r,a,rfl⟩ := stage_repr S Q hQ T w hx
  refine ⟨r,a,rfl,?_⟩
  rintro _ ⟨z,rfl⟩ _
  apply (path_vle S Q hQ T w r.i r.U (on_stage S Q hQ T w r) a 1 z).mp
  rw [map_one,valuation_le_iff]
  exact ((mem_spa_iff _ _).mp z.property).2 _ h

/-- No uniformity is assumed in the reverse implication. Density suffices
because the plus ring is open and multiplying by a pseudo-uniformizer
takes power-bounded elements into the plus ring. -/
theorem uniform_iff_small (hd : Dense D) :
    IsUniform B ↔ IsBounded (smallImages S Q hQ T w) := by
  rw [smallImages_eq]
  constructor
  · intro hu
    exact IsUniform.isBounded_powerBoundedSubring.subset
      (fun _ hx ↦ S.isRingOfIntegralElements.le_powerBoundedSubring hx.2)
  intro h
  have hs : IsBounded (S.plus : Set B) := by
    apply h.closure.subset
    intro x hx
    rw [mem_closure_iff]
    intro U hU hxU
    obtain ⟨y,hy,hyU,hy'⟩ := hd.exists_mem_open
      (hU.inter S.isRingOfIntegralElements.isOpen) ⟨x,hxU,hx⟩
    exact ⟨y,hyU,hy,hy'⟩
  obtain ⟨v,hv⟩ := IsTateRing.exists_isPseudoUniformizer (A := B)
  apply isUniform_iff.mpr
  refine ((isBounded_singleton (↑hv.isUnit.unit⁻¹ : B)).mul hs).subset ?_
  intro x hx
  have ht : IsTopologicallyNilpotent (v*x) := by
    rw [mul_comm]
    exact IsPowerBounded.isTopologicallyNilpotent_mul hx hv.isTopologicallyNilpotent
  exact ⟨_,rfl,_,S.isRingOfIntegralElements.mem_of_isTopologicallyNilpotent ht,
    hv.isUnit.unit.inv_mul_cancel_left x⟩

end ScottishTwentyFive.Eventual.Rigid
end
