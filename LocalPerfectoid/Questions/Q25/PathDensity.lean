module
public import LocalPerfectoid.Questions.Q25.OverlapLift

/-! # Density on a refined cone chart -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace Opposite
open ScottishBook.Question26 Model Local ScottishTwentyOne.Tilde

set_option maxHeartbeats 1300000
variable {X Y Z : PreAdicSpace.{0}}



variable (F : X ⟶ X)

section
variable (L : ℕ → (Y ⟶ X)) (hl : ∀ n, L (n+1) ≫ F = L n)

include hl in
theorem stage_subset {i j : ℕ} (h : i ≤ j) :
    imageSections (L i) ⊆ imageSections (L j) := by
  induction j, h using Nat.le_induction with
  | base => exact Set.Subset.rfl
  | succ j h ih => exact ih.trans (by rw [← hl j]; exact imageSections_comp _ _)
end

section Refinement

variable {B : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B]
    (S : Pair B) (Q : PairOfDefinition B) (hQ : Q.ringOfDefinition ≤ S.plus)
    {C : Type} [CommRing C] [UniformSpace C] [IsUniformAddGroup C]
    [IsTopologicalRing C] [IsTateRing C] [CompleteSpace C] [T2Space C]
    [IsUniform C] (R : Pair C) (W : PairOfDefinition C) (hW : W.ringOfDefinition ≤ R.plus)
    (j : aff R W hW ⟶ aff S Q hQ)

variable (L : ℕ → (aff S Q hQ ⟶ X)) (hl : ∀ n, L (n+1) ≫ F = L n)

include hl in
theorem stage_refinement (hX : isSheafy X) (hd : Dense (⋃ n, imageSections (L n)))
    (hf : let v := (presentationLimitHomPairHom Q W S R hQ hW j).toRingHom
          Dense {x : C | ∃ a b : B, IsUnit (v b) ∧ x * v b = v a}) :
    Dense ((⋃ n, imageSections (j ≫ L n))) := by
  let I := presentationLimitPreAdicSpaceTopIso W R.plus
    R.isRingOfIntegralElements.isPowerBounded_of_mem hW
  let u := (presentationLimitHomPairHom Q W S R hQ hW j).toRingHom
  let s := I.inv.val ⁻¹' (⋃ n, imageSections (j ≫ L n))
  have h : Dense s := by
    apply dense_of_fractions s u hf
    · intro a ha b hb
      change I.inv.val (a*b) ∈ (⋃ n, imageSections (j ≫ L n))
      rw [map_mul]
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp ha
      obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hb
      have hm : ∀ n, (j ≫ L (n+1)) ≫ F = j ≫ L n := fun _ ↦ by rw [Category.assoc,hl]
      exact Set.mem_iUnion.mpr ⟨max i k,image_mul _
        (stage_subset F (fun n ↦ j ≫ L n) hm (le_max_left i k) hi)
        (stage_subset F (fun n ↦ j ≫ L n) hm (le_max_right i k) hk)⟩
    · intro a ha hu
      have h' : IsUnit (I.inv.val a) := hu.map I.inv.val
      have e : I.inv.val (↑hu.unit⁻¹) = (↑h'.unit⁻¹ : SpaceSections (aff R W hW)) := by
        apply h'.mul_left_cancel
        rw [← map_mul,hu.mul_val_inv,map_one,h'.mul_val_inv]
      change I.inv.val (↑hu.unit⁻¹) ∈ (⋃ n, imageSections (j ≫ L n))
      rw [e]
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp ha
      exact Set.mem_iUnion.mpr ⟨i,image_inv _ hX hi h'⟩
    · intro a
      unfold u
      rw [presentationLimitHomPairHom_toRingHom,
        presentationLimitHomRingHom_eq_comp_presentationLimitAppTop,
        presentationLimitAppTop_eq_appTop_comp,RingHom.comp_apply,RingHom.comp_apply]
      apply closure_minimal _ (isClosed_closure.preimage
        (I.hom.property.comp j.continuous_appTop)) (hd _)
      intro z hz
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hz
      apply subset_closure
      change I.inv.val (I.hom.val (j.appTop z)) ∈ (⋃ n, imageSections (j ≫ L n))
      rw [presentationLimitPreAdicSpaceTopIso_hom_inv_id_apply]
      refine Set.mem_iUnion.mpr ⟨i,?_⟩
      exact appTop_map _ _ hi
  intro x
  have he : I.inv.val (I.hom.val x) = x :=
    presentationLimitPreAdicSpaceTopIso_hom_inv_id_apply _ _ _ _ _
  rw [←he]
  apply closure_minimal _ (isClosed_closure.preimage I.inv.property) (h _)
  exact fun _ h' ↦ subset_closure h'

end Refinement
end ScottishTwentyFive.Eventual.Rigid
end
