module
public import LocalPerfectoid.Questions.Q25.UniformModel

/-! # Transferring tilde-limit density between unrelated covers -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace
open ScottishBook.Question26 Model Local ScottishTwentyOne.Tilde

variable {X Y Z : PreAdicSpace.{0}} {F : X ⟶ X}

/-- A stably uniform affinoid through each point, without any condition on
pullbacks from the tower. -/
def StableOpens (Z : PreAdicSpace.{0}) : Prop :=
  ∀ z : Z, ∃ (B : Type) (_ : CommRing B) (_ : UniformSpace B) (_ : IsUniformAddGroup B)
      (_ : IsTopologicalRing B) (_ : IsTateRing B) (_ : CompleteSpace B) (_ : T2Space B)
      (_ : IsStablyUniform B) (S : Pair B)
      (Q : PairOfDefinition B) (hQ : Q.ringOfDefinition ≤ S.plus)
      (w : aff S Q hQ ⟶ Z), IsOpenImmersion w ∧ z ∈ Set.range w.base

theorem FractionDense.cancel (i : X ⟶ Y) (j : Y ⟶ Z) (h : FractionDense (i ≫ j)) :
    FractionDense i := by
  refine Dense.mono ?_ h
  rintro x ⟨a, b, hb, e⟩
  rw [PreAdicSpace.Hom.appTop_comp] at hb e
  exact ⟨j.appTop a, j.appTop b, hb, e⟩

theorem FractionDense.of_chart
    {B : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B]
    (S : Pair B) (Q : PairOfDefinition B) (hQ : Q.ringOfDefinition ≤ S.plus)
    {C : Type} [CommRing C] [UniformSpace C] [IsUniformAddGroup C]
    [IsTopologicalRing C] [IsTateRing C] [CompleteSpace C] [T2Space C]
    (R : Pair C) (W : PairOfDefinition C) (hW : W.ringOfDefinition ≤ R.plus)
    (w : aff R W hW ⟶ aff S Q hQ)
    (hd : let v := (presentationLimitHomPairHom Q W S R hQ hW w).toRingHom
      Dense {x : C | ∃ a b : B, IsUnit (v b) ∧ x * v b = v a}) : FractionDense w := by
  let I := presentationLimitPreAdicSpaceTopIso W R.plus
    R.isRingOfIntegralElements.isPowerBounded_of_mem hW
  let J := presentationLimitPreAdicSpaceTopIso Q S.plus
    S.isRingOfIntegralElements.isPowerBounded_of_mem hQ
  let v := (presentationLimitHomPairHom Q W S R hQ hW w).toRingHom
  have hv (a : B) : I.inv.val (v a) = w.appTop (J.inv.val a) := by
    unfold v
    rw [presentationLimitHomPairHom_toRingHom,
      presentationLimitHomRingHom_eq_comp_presentationLimitAppTop,
      presentationLimitAppTop_eq_appTop_comp, RingHom.comp_apply, RingHom.comp_apply]
    exact presentationLimitPreAdicSpaceTopIso_hom_inv_id_apply _ _ _ _ _
  intro x
  have hx : I.inv.val (I.hom.val x) = x :=
    presentationLimitPreAdicSpaceTopIso_hom_inv_id_apply _ _ _ _ _
  rw [← hx]
  apply closure_minimal _ (isClosed_closure.preimage I.inv.property) (hd (I.hom.val x))
  rintro y ⟨a, b, hb, e⟩
  have hu : IsUnit (I.inv.val (v b)) := hb.map _
  have he : I.inv.val y * I.inv.val (v b) = I.inv.val (v a) := by rw [← map_mul, e]
  rw [hv] at hu
  rw [hv, hv] at he
  exact subset_closure ⟨J.inv.val a, J.inv.val b, hu, he⟩

theorem StableOpens.uniform (h : StableOpens Z) : UniformOpens Z := by
  intro z U hz
  obtain ⟨B, _, _, _, _, _, _, _, hb, S, Q, hQ, w, hw, ⟨x, rfl⟩⟩ := h z
  obtain ⟨C, _, _, _, _, _, _, _, hu, R, hR, W, hW, j, hj, ⟨t, ht⟩, ho, _⟩ :=
    stable_refinement S Q hQ x ((Opens.map w.base).obj U) hz
  refine ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance,
    inferInstance, hu, R, hR, W, hW, j ≫ w, inferInstance, ⟨t, congrArg w.base ht⟩, ?_⟩
  rintro _ ⟨a, rfl⟩
  exact ho (Set.mem_range_self a)

end ScottishTwentyFive.Eventual.Rigid
end
