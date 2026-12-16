module
public import LocalPerfectoid.Questions.Q25.JointSections
public import LocalPerfectoid.Questions.Q25.AllRanks

/-! # Transport along inclusion of level images -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace UniformSpace
open ScottishBook.Question26 LocalPerfectoid.Sparse LocalPerfectoid.ScottishBook.Step
open Huber.PairOfDefinition Model Local Opposite

set_option maxHeartbeats 1800000

variable {C : Type} [CommRing C] [UniformSpace C] [IsUniformAddGroup C]
    [IsTopologicalRing C] [IsTateRing C] [CompleteSpace C] [T2Space C]
    (R : Pair C) (hR : IsSheafyForEveryPresentation R.plus)
    (W : PairOfDefinition C) (hW : W.ringOfDefinition ≤ R.plus)
variable {B : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B]
    (S : Pair B) (hS : IsSheafyForEveryPresentation S.plus)
    (Q : PairOfDefinition B) (hQ : Q.ringOfDefinition ≤ S.plus)
variable {X Z : PreAdicSpace.{0}}

variable (l : aff R W hW ⟶ X) (m : aff S Q hQ ⟶ X)
    (hs : Set.range m.base ⊆ Set.range l.base)
    (U : Opens X) (h : ⊤ ≤ (Opens.map l.base).obj U) (k : ⊤ ≤ (Opens.map m.base).obj U)
    (a : X.toRingPresheafedSpace.presheaf.obj (op U))

omit [IsUniformAddGroup C] [CompleteSpace C] [T2Space C]
    [IsUniformAddGroup B] [CompleteSpace B] [T2Space B] in
include hs h in
theorem on_smaller : ⊤ ≤ (Opens.map m.base).obj U := by
  intro z _
  change m.base z ∈ U
  obtain ⟨y,hy⟩ := hs ⟨z,rfl⟩
  rw [←hy]
  exact h (Opens.mem_top y)

theorem value_match (b : X.toRingPresheafedSpace.presheaf.obj (op U))
    (x : spa R.plus) (y : spa S.plus) (e : l.base x = m.base y) :
    x.val.valuation (pullToChart R W hW l U h a) ≤ x.val.valuation (pullToChart R W hW l U h b) ↔
      y.val.valuation (pullToChart S Q hQ m U k a) ≤ y.val.valuation (pullToChart S Q hQ m U k b) := by
  rw [pull_vle,pull_vle]
  exact (show ∀ (z z' : X) (_ : z = z') (hz : z ∈ U) (hz' : z' ∈ U),
      vleAt X U a b z hz ↔ vleAt X U a b z' hz' from by
    rintro z _ rfl _ _
    rfl) _ _ e _ _

include hs in
theorem joint_plus (z : C × B) (hz : z ∈ joint R W hW S Q hQ l m)
    (ha : z.1 ∈ R.plus) : z.2 ∈ S.plus := by
  obtain ⟨U,h,k,a,rfl⟩ := hz
  apply S.isRingOfIntegralElements.mem_of_forall_vle_one
  intro y hy
  obtain ⟨x,hx⟩ := hs ⟨⟨y,hy⟩,rfl⟩
  have hxy := value_match R W hW S Q hQ l m U h k a 1 x ⟨y,hy⟩ hx
  simp only [map_one (pullToChart R W hW l U h),map_one (pullToChart S Q hQ m U k),
    valuation_le_iff] at hxy
  exact hxy.mp (((mem_spa_iff _ _).mp x.property).2 _ ha)

include hs in
theorem joint_nil (ha : IsTopologicallyNilpotent (pullToChart R W hW l U h a)) :
    IsTopologicallyNilpotent (pullToChart S Q hQ m U k a) := by
  rw [nilpotent_all R] at ha
  rw [nilpotent_all S]
  intro y
  obtain ⟨x,hx⟩ := hs ⟨y,rfl⟩
  have hx' := ha x
  by_contra! hle
  apply (not_le_of_gt hx')
  have hxy := value_match R W hW S Q hQ l m U h k 1 a x y hx
  simp only [map_one] at hxy
  exact hxy.mpr hle

end ScottishTwentyFive.Eventual.Rigid
end
