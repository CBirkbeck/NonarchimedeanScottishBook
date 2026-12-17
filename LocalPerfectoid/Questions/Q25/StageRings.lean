module

public import LocalPerfectoid.Questions.Q25.StageRange

/-! # Pullback to the coordinate ring of a chart -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace
open ScottishBook.Question26 Model Local ScottishTwentyOne.Tilde

set_option maxHeartbeats 1500000

variable {X Y Z : PreAdicSpace.{0}} {F : X ⟶ X} (T : PathCone F Y) (w : Z ⟶ Y)

open CategoryTheory.Limits

variable (a : AffineOpen Y)

local notation "I" => presentationLimitPreAdicSpaceTopIso a.Q a.S.plus
  a.S.isRingOfIntegralElements.isPowerBounded_of_mem a.hQ

/-- The map to the coordinate ring of a chart, in place of its canonically
isomorphic ring of global functions. -/
def stageRingMap : ↥(colimit (stageDiagram T a.j)) →+* a.B :=
  (I).hom.val.comp (stageColimitMap T a.j)

theorem stageRingMap_ι (b : StageOpen T a.j) (x : b.chart.B) :
    let J := presentationLimitPreAdicSpaceTopIso b.chart.Q b.chart.S.plus
      b.chart.S.isRingOfIntegralElements.isPowerBounded_of_mem b.chart.hQ
    stageRingMap T a ((colimit.ι (stageDiagram T a.j) b).hom (J.inv.val x)) =
      (b.chart.pull a b.factor).toRingHom x := by
  intro J
  have h : stageColimitMap T a.j ((colimit.ι (stageDiagram T a.j) b).hom (J.inv.val x)) =
      b.factor.appTop (J.inv.val x) :=
    congrArg (fun k ↦ k.hom (J.inv.val x)) (colimit.ι_desc (stageCocone T a.j) b)
  rw [stageRingMap,RingHom.comp_apply,h]
  unfold AffineOpen.pull
  rw [presentationLimitHomPairHom_toRingHom,
    presentationLimitHomRingHom_eq_comp_presentationLimitAppTop,
    presentationLimitAppTop_eq_appTop_comp, RingHom.comp_apply, RingHom.comp_apply]

theorem stageRingMap_dense_iff :
    DenseRange (stageRingMap T a) ↔ DenseRange (stageColimitMap T a.j) := by
  constructor
  · intro h x
    have he : (I).inv.val ((I).hom.val x) = x := congrArg (fun g ↦ g.val x) (I).hom_inv_id
    rw [← he]
    apply closure_minimal _ (isClosed_closure.preimage (I).inv.property) (h _)
    rintro _ ⟨b,rfl⟩
    apply subset_closure
    exact ⟨b,(congrArg (fun g ↦ g.val (stageColimitMap T a.j b)) (I).hom_inv_id).symm⟩
  · intro h x
    have he : (I).hom.val ((I).inv.val x) = x := congrArg (fun g ↦ g.val x) (I).inv_hom_id
    rw [← he]
    apply closure_minimal _ (isClosed_closure.preimage (I).hom.property) (h _)
    rintro _ ⟨b,rfl⟩
    exact subset_closure ⟨b,rfl⟩

end ScottishTwentyFive.Eventual.Rigid
end
