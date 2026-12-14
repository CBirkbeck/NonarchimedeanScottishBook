module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Topology.Sheaves.Sheaf

@[expose] public section

/-!
# Problem 26. Constant restrictions on the slice of the site of opens

On an irreducible space, an abelian presheaf with invertible restrictions
between nonempty opens, vanishing on the empty open, is a sheaf. The same
argument works on the slice site over any open. We use this to compute
colimits of such sheaves sectionwise.
-/

open CategoryTheory TopologicalSpace CategoryTheory.Limits Opposite

namespace ScottishTwentySix

universe u

variable {X : TopCat.{u}} {W : Opens X}

/-- Invertibility of restrictions, including restrictions between opens of
the slice site that have different structure maps to W. -/
def RigidRestrictions (F : (Over W)ᵒᵖ ⥤ AddCommGrpCat.{u}) : Prop :=
  ∀ (U V : Over W) (i : U ⟶ V), Nonempty U.left → IsIso (F.map i.op)

private theorem point_in_sieve {V : Over W} {S : Sieve V}
    (hS : S ∈ ((Opens.grothendieckTopology X).over W) V) (hv : Nonempty V.left) :
    ∃ (U : Over W) (i : U ⟶ V), S i ∧ Nonempty U.left := by
  obtain ⟨x,hx⟩ := hv
  obtain ⟨U,i,hi,h⟩ := (Opens.mem_grothendieckTopology X).mp
    (((Opens.grothendieckTopology X).mem_over_iff _).mp hS) x hx
  exact ⟨Over.mk (i ≫ V.hom),Over.homMk i,(Sieve.overEquiv_iff _ _).mp hi,⟨⟨x,h⟩⟩⟩

theorem empty_value (F : Sheaf ((Opens.grothendieckTopology X).over W) AddCommGrpCat.{u})
    (U : Over W) (hU : ¬ Nonempty U.left) : IsZero (F.obj.obj (op U)) := by
  apply IsTerminal.isZero
  exact F.isTerminalOfBotCover U
    (((Opens.grothendieckTopology X).mem_over_iff _).mpr
      ((Opens.mem_grothendieckTopology X).mpr fun x hx ↦ (hU ⟨⟨x,hx⟩⟩).elim))

theorem isSheaf_of_restrictions [IrreducibleSpace X]
    (F : (Over W)ᵒᵖ ⥤ AddCommGrpCat.{u}) (h : RigidRestrictions F)
    (h0 : ∀ U : Over W, ¬ Nonempty U.left → IsZero (F.obj (op U))) :
    Presheaf.IsSheaf ((Opens.grothendieckTopology X).over W) F := by
  intro E V S hS t ht
  by_cases hv : Nonempty V.left
  · obtain ⟨U,i,hi,hu⟩ := point_in_sieve hS hv
    have := h U V i hu
    let y : E ⟶ F.obj (op V) := (t i hi : E ⟶ _) ≫ inv (F.map i.op)
    have hy : y ≫ F.map i.op = t i hi := by simp [y]
    refine ⟨y,?_,?_⟩
    · intro T j hj
      change y ≫ F.map j.op = t j hj
      by_cases hx : Nonempty T.left
      · obtain ⟨x,hx⟩ := hx
        obtain ⟨z,hz⟩ := hu
        obtain ⟨a,ha⟩ := nonempty_preirreducible_inter U.left.isOpen T.left.isOpen
          ⟨z,hz⟩ ⟨x,hx⟩
        let R : Over W := Over.mk (homOfLE
          (show U.left ⊓ T.left ≤ W from inf_le_left.trans U.hom.le))
        let g : R ⟶ U := Over.homMk (homOfLE inf_le_left)
        let k : R ⟶ T := Over.homMk (homOfLE inf_le_right)
        have := h R T k ⟨⟨a,ha⟩⟩
        have e : g ≫ i = k ≫ j := by ext; apply Subsingleton.elim
        apply (cancel_mono (F.map k.op)).mp
        rw [Category.assoc,← F.map_comp,← op_comp,← e,op_comp,F.map_comp,
          ← Category.assoc,hy]
        exact ht g k hi hj e
      exact (h0 T hx).eq_of_tgt _ _
    · intro y' hy'
      apply (cancel_mono (F.map i.op)).mp
      exact (hy' i hi).trans hy.symm
  · refine ⟨(0 : E ⟶ F.obj (op V)),?_,fun z _ ↦ (h0 V hv).eq_of_tgt _ _⟩
    intro U i hi
    have hu : ¬ Nonempty U.left := fun ⟨⟨x,hx⟩⟩ ↦ hv ⟨⟨x,i.left.le hx⟩⟩
    exact (h0 U hu).eq_of_tgt _ _

end ScottishTwentySix
