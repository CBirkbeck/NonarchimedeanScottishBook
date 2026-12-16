module
public import LocalPerfectoid.Questions.Q25.ChartRatio

/-! # Propagation along a tree of strongly noetherian affinoid charts -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace UniformSpace
open Huber.PairOfDefinition ScottishBook.Question26 Model Local Descent
attribute [local instance] Classical.decEq
set_option maxHeartbeats 2300000

open ScottishNine.LaurentTree
namespace AffineOpen
variable {Y : PreAdicSpace.{0}}

/-- A predicate on strongly noetherian charts descends from an open
cover if it descends on each binary Laurent cut, including the overlap. -/
theorem chart_descent (C : AffineOpen Y → Prop) (b : AffineOpen Y)
    [IsStronglyNoetherian b.B] [Nonempty (spa b.S.plus)]
    (h : ∀ (a : AffineOpen Y) [IsStronglyNoetherian a.B] (x : a.B),
      (∀ (d : AffineOpen Y) [IsStronglyNoetherian d.B],
        Set.range d.j.base = a.j.base '' {z : spa a.S.plus | z.val.valuation x ≤ 1} → C d) →
      (∀ (d : AffineOpen Y) [IsStronglyNoetherian d.B],
        Set.range d.j.base = a.j.base '' {z : spa a.S.plus | 1 ≤ z.val.valuation x} → C d) →
      (∀ (d : AffineOpen Y) [IsStronglyNoetherian d.B],
        Set.range d.j.base = a.j.base '' {z : spa a.S.plus | z.val.valuation x = 1} → C d) → C a)
    (hloc : ∀ z : spa b.S.plus, ∃ V : Set (spa b.S.plus), IsOpen V ∧ z ∈ V ∧
      ∀ q : b.Q.Presentation, Admissible q → domain b.S.plus q ⊆ V →
        ∀ (d : AffineOpen Y) [IsStronglyNoetherian d.B],
          Set.range d.j.base = b.j.base '' domain b.S.plus q → C d) : C b := by
  let F (p : b.Q.Presentation) := ∀ (d : AffineOpen Y) [IsStronglyNoetherian d.B],
    Set.range d.j.base = b.j.base '' domain b.S.plus p → C d
  have hcut : Cuts b.S.plus F := by
    intro p c u v _ _ hv hl hr ho a _ ha
    obtain ⟨x,h₁,h₂,h₃⟩ := chart_ratio b a p ha c u v hv
    exact h a x (fun d _ hd ↦ hl d (hd.trans h₁))
      (fun d _ hd ↦ hr d (hd.trans h₂)) (fun d _ hd ↦ ho d (hd.trans h₃))
  choose V hopen hz hh using hloc
  have hc : ⋃ i, V i = Set.univ :=
    Set.eq_univ_of_forall fun z ↦ Set.mem_iUnion.mpr ⟨z,hz z⟩
  have hall := ScottishNine.LaurentTree.global b.S.plus V hopen hc F hcut
    (fun q hq i ↦ hh i q hq)
  exact hall b (by rw [domain_trivial]; exact Set.image_univ.symm)

end AffineOpen
end ScottishTwentyFive.Eventual.Rigid
end
