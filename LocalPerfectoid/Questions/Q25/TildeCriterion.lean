module
public import LocalPerfectoid.Questions.Q25.StableRefine

/-! # Tilde-limit criterion using the original ambient cover -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace Opposite
open ScottishBook.Question26 Model Local ScottishTwentyOne.Tilde

variable {X Y Z : PreAdicSpace.{0}}

variable {F : X ⟶ X} (T : PathCone F Y)

/-- A tilde-limit cover by stably uniform Tate charts, with the usual
density of pullbacks from opens of finite levels. -/
def StableCover : Prop :=
  ∀ y : Y, ∃ (B : Type) (_ : CommRing B) (_ : UniformSpace B) (_ : IsUniformAddGroup B)
    (_ : IsTopologicalRing B) (_ : IsTateRing B) (_ : CompleteSpace B) (_ : T2Space B)
    (_ : IsStablyUniform B) (S : Pair B) (_ : IsSheafyForEveryPresentation S.plus)
    (Q : PairOfDefinition B) (hQ : Q.ringOfDefinition ≤ S.plus)
    (w : aff S Q hQ ⟶ Y), IsOpenImmersion w ∧ y ∈ Set.range w.base ∧ Dense (T.images w)

section Refinement

variable {B : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B]
    (S : Pair B) (Q : PairOfDefinition B) (hQ : Q.ringOfDefinition ≤ S.plus)
    {C : Type} [CommRing C] [UniformSpace C] [IsUniformAddGroup C]
    [IsTopologicalRing C] [IsTateRing C] [CompleteSpace C] [T2Space C]
    [IsUniform C] (R : Pair C) (W : PairOfDefinition C) (hW : W.ringOfDefinition ≤ R.plus)
    (j : aff R W hW ⟶ aff S Q hQ) (w : aff S Q hQ ⟶ Y)

theorem dense_refinement (hX : isSheafy X) (hd : Dense (T.images w))
    (hf : let v := (presentationLimitHomPairHom Q W S R hQ hW j).toRingHom
          Dense {x : C | ∃ a b : B, IsUnit (v b) ∧ x * v b = v a}) :
    Dense (T.images (j ≫ w)) := by
  let I := presentationLimitPreAdicSpaceTopIso W R.plus
    R.isRingOfIntegralElements.isPowerBounded_of_mem hW
  let u := (presentationLimitHomPairHom Q W S R hQ hW j).toRingHom
  let s := I.inv.val ⁻¹' T.images (j ≫ w)
  have h : Dense s := by
    apply dense_of_fractions s u hf
    · intro a ha b hb
      change I.inv.val (a * b) ∈ T.images (j ≫ w)
      rw [map_mul]
      exact T.images_mul _ ha hb
    · intro a ha hu
      have h' : IsUnit (I.inv.val a) := hu.map I.inv.val
      have e : I.inv.val (↑hu.unit⁻¹) = (↑h'.unit⁻¹ : SpaceSections (aff R W hW)) := by
        apply h'.mul_left_cancel
        rw [← map_mul, hu.mul_val_inv, map_one, h'.mul_val_inv]
      change I.inv.val (↑hu.unit⁻¹) ∈ T.images (j ≫ w)
      rw [e]
      exact T.images_inv _ hX ha h'
    · intro a
      unfold u
      rw [presentationLimitHomPairHom_toRingHom,
        presentationLimitHomRingHom_eq_comp_presentationLimitAppTop,
        presentationLimitAppTop_eq_appTop_comp, RingHom.comp_apply, RingHom.comp_apply]
      apply closure_minimal _ (isClosed_closure.preimage
        (I.hom.property.comp j.continuous_appTop)) (hd _)
      intro z hz
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
      apply subset_closure
      change I.inv.val (I.hom.val (j.appTop z)) ∈ T.images (j ≫ w)
      rw [presentationLimitPreAdicSpaceTopIso_hom_inv_id_apply]
      refine Set.mem_iUnion.mpr ⟨i, ?_⟩
      rw [Category.assoc]
      exact appTop_map _ _ hi
  intro x
  have he : I.inv.val (I.hom.val x) = x :=
    presentationLimitPreAdicSpaceTopIso_hom_inv_id_apply _ _ _ _ _
  rw [← he]
  apply closure_minimal _ (isClosed_closure.preimage I.inv.property) (h _)
  exact fun _ h' ↦ subset_closure h'

end Refinement

/-- Density on a stably uniform cover propagates to a basis of arbitrarily
small uniform charts. The original charts can cross return domains. -/
theorem StableCover.basis (hX : isSheafy X) (h : StableCover T) : UniformBasis T := by
  intro y O hy
  obtain ⟨B, _, _, _, _, _, _, _, _, S, _, Q, hQ, w, hw, ⟨x, rfl⟩, hd⟩ := h y
  obtain ⟨C, _, _, _, _, _, _, _, _, R, hR, W, hW, j, hj, ⟨z, hz⟩, ho, hf⟩ :=
    stable_refinement S Q hQ x ((Opens.map w.base).obj O) hy
  refine ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, R, hR, W, hW, j ≫ w, inferInstance,
    ⟨z, congrArg w.base hz⟩, ?_, dense_refinement T S Q hQ R W hW j w hX hd hf⟩
  rintro _ ⟨a, rfl⟩
  exact ho (Set.mem_range_self a)

variable (p : ℕ) [Fact p.Prime]

theorem PerfectCover.stable (h : PerfectCover T p) : StableCover T := by
  intro y
  obtain ⟨B, _, _, _, _, _, _, _, _, S, hS, Q, hQ, w, hw, hy, hd⟩ := h y
  exact ⟨B, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, LocalPerfectoid.ScottishBook.Step.stable p B, S, hS, Q, hQ, w, hw,
    hy, hd⟩

theorem PerfectCover.space (hY : isSheafy Y) (h : PerfectCover T p) :
    IsPerfectoidSpace p Y := by
  have h' (y : Y) : ∃ U ∈ Y.propOpens (IsPerfectoidAffinoid p), y ∈ U := by
    obtain ⟨B, _, _, _, _, _, _, _, hp, S, hS, Q, hQ, w, hw, hy, hd⟩ := h y
    let U : Opens Y := ⟨Set.range w.base, w.isOpenEmbedding.isOpenMap.isOpen_range⟩
    refine ⟨U, (mem_propOpens_iff _).mpr ?_, hy⟩
    exact ⟨B, _, _, _, _, _, _, _, hp, S, hS, Q, hQ,
      ⟨(IsOpenImmersion.isoRestrictOfRangeEq w (O := U) rfl).symm⟩⟩
  refine ⟨Fact.out, isAdic_iff.mpr ⟨hY, ?_⟩, h'⟩
  have ha (y : Y) : ∃ U ∈ Y.affinoidOpens, y ∈ U := by
    obtain ⟨U, hU, hy⟩ := h' y
    obtain ⟨B, _, _, _, _, _, _, _, _, S, _, Q, hQ, e⟩ := (mem_propOpens_iff _).mp hU
    exact ⟨U, (mem_propOpens_iff _).mpr ((isAffinoid_iff _).mpr ⟨B, _, _, _, _, S, Q, hQ, e⟩), hy⟩
  choose U hU hy using ha
  exact isLocallyAffinoid_of_jointly_surjective (fun y ↦ Y.ofRestrict (U y).isOpenEmbedding)
    (fun y ↦ isLocallyAffinoid_of_isAffinoid ((mem_propOpens_iff _).mp (hU y)))
    (fun y ↦ ⟨y, ⟨y, hy y⟩, rfl⟩)

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [IsPerfectoidField p K] {I : Type*} (R : I → ReturnChart F K)

/-- Relative to any periodic return cover, density on a perfectoid cover
is equivalent to density on a stably uniform cover and satisfaction of
the finite bounded reduction tests. -/
theorem tilde_cover_iff (hX : isSheafy X) (hY : isSheafy Y)
    (hR : ∀ x : X, ∃ i, x ∈ Set.range (R i).j.base) :
    PerfectCover T p ↔ StableCover T ∧ ∀ i, (R i).test p := by
  constructor
  · intro h
    have hs := PerfectCover.stable T p h
    exact ⟨hs, (tilde_iff T R p hY (StableCover.basis T hX hs) hR).mp (PerfectCover.space T p hY h)⟩
  · rintro ⟨hs, ht⟩
    exact perfect_cover T p R hY hR
      (fun i ↦ UniformBasis.approx T (R i) (StableCover.basis T hX hs)) ht

theorem stable_tilde_iff (hX : isSheafy X) (hY : isSheafy Y) (h : StableCover T)
    (hR : ∀ x : X, ∃ i, x ∈ Set.range (R i).j.base) :
    IsPerfectoidSpace p Y ↔ ∀ i, (R i).test p :=
  tilde_iff T R p hY (StableCover.basis T hX h) hR

end ScottishTwentyFive.Eventual.Rigid
end
