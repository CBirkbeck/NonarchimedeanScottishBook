module
public import LocalPerfectoid.Questions.Q25.RefineTop

/-! # Passing density through nested rational opens -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace Opposite
open ScottishBook.Question26 Model Local ScottishTwentyOne.Tilde

set_option maxHeartbeats 1300000
variable {X Y Z : PreAdicSpace.{0}}


variable {C : Type} [CommRing C] [UniformSpace C] [IsUniformAddGroup C]
    [IsTopologicalRing C] [IsTateRing C] [CompleteSpace C] [T2Space C] [IsUniform C]

private theorem lift_fractions {A B : Type} [CommRing A] [CommRing B] [TopologicalSpace B]
    (u : A →+* B) (v : B →+* C) (hv : Continuous v) (s : Set C)
    (hd : Dense {x : B | ∃ a b : A, IsUnit (u b) ∧ x * u b = u a})
    (hm : ∀ a ∈ s, ∀ b ∈ s, a*b ∈ s)
    (hi : ∀ a ∈ s, ∀ h : IsUnit a, (↑h.unit⁻¹ : C) ∈ s)
    (h : ∀ a, v (u a) ∈ closure s) (b : B) : v b ∈ closure s := by
  apply closure_minimal _ (isClosed_closure.preimage hv) (hd b)
  rintro x ⟨a,t,ht,he⟩
  have hu : IsUnit (v (u t)) := ht.map v
  have hh : v x = v (u a) * (↑hu.unit⁻¹ : C) := by
    rw [←he,map_mul,mul_assoc,hu.mul_val_inv,mul_one]
  change v x ∈ closure s
  rw [hh]
  apply closure_minimal _ (isClosed_closure.preimage (continuous_id.mul continuous_const)) (h a)
  intro z hz
  apply closure_minimal _ (isClosed_closure.preimage (continuous_const.mul continuous_id))
    (closure_inv s hi (h t) hu)
  exact fun t ht ↦ subset_closure (hm z hz t ht)

variable {F : X ⟶ X} (T : PathCone F Y)
  (R : Pair C) (W : PairOfDefinition C) (hW : W.ringOfDefinition ≤ R.plus)
  {D E : PreAdicSpace.{0}}

/-- Assume V ⊆ E ⊆ D ⊆ Z with E rational in Z and V rational in D.
Density of finite-stage pullbacks on Z passes to V if V is uniform.
Neither Z nor E needs to be uniform. -/
theorem nested_dense (hX : isSheafy X) (w : Z ⟶ Y) (j : D ⟶ Z) (k : E ⟶ D)
    (l : aff R W hW ⟶ E) (hd : Dense (T.images w))
    (hk : FractionDense (k ≫ j)) (hl : FractionDense (l ≫ k)) :
    Dense (T.images (l ≫ k ≫ j ≫ w)) := by
  let I := presentationLimitPreAdicSpaceTopIso W R.plus
    R.isRingOfIntegralElements.isPowerBounded_of_mem hW
  let g := l ≫ k ≫ j ≫ w
  let s := I.inv.val ⁻¹' T.images g
  have hm : ∀ a ∈ s, ∀ b ∈ s, a*b ∈ s := by
    intro a ha b hb
    change I.inv.val (a*b) ∈ T.images g
    rw [map_mul]
    exact T.images_mul _ ha hb
  have hi : ∀ a ∈ s, ∀ h : IsUnit a, (↑h.unit⁻¹ : C) ∈ s := by
    intro a ha hu
    have h' : IsUnit (I.inv.val a) := hu.map I.inv.val
    have e : I.inv.val (↑hu.unit⁻¹) = (↑h'.unit⁻¹ : SpaceSections (aff R W hW)) := by
      apply h'.mul_left_cancel
      rw [← map_mul,hu.mul_val_inv,map_one,h'.mul_val_inv]
    change I.inv.val (↑hu.unit⁻¹) ∈ T.images g
    rw [e]
    exact T.images_inv _ hX ha h'
  have hE (b : SpaceSections E) : I.hom.val (l.appTop b) ∈ closure s := by
    refine lift_fractions (k ≫ j).appTop (I.hom.val.comp l.appTop)
      (I.hom.property.comp l.continuous_appTop) s hk hm hi ?_ b
    intro a
    apply closure_minimal _ (isClosed_closure.preimage (I.hom.property.comp
      (l.continuous_appTop.comp (k ≫ j).continuous_appTop))) (hd a)
    intro z hz
    obtain ⟨i,hi'⟩ := Set.mem_iUnion.mp hz
    apply subset_closure
    change I.inv.val (I.hom.val (l.appTop ((k ≫ j).appTop z))) ∈ T.images g
    rw [presentationLimitPreAdicSpaceTopIso_hom_inv_id_apply]
    refine Set.mem_iUnion.mpr ⟨i,?_⟩
    unfold g
    have htop := appTop_map l ((k ≫ j) ≫ w ≫ T.level i)
      (appTop_map (k ≫ j) (w ≫ T.level i) hi')
    simp only [Category.assoc] at htop ⊢
    exact htop
  intro x
  have hD (a : SpaceSections D) : I.hom.val ((l ≫ k).appTop a) ∈ closure s := by
    rw [PreAdicSpace.Hom.appTop_comp,RingHom.comp_apply]
    exact hE _
  have hx := lift_fractions (l ≫ k).appTop I.hom.val I.hom.property s hl hm hi hD x
  have he : I.inv.val (I.hom.val x) = x :=
    presentationLimitPreAdicSpaceTopIso_hom_inv_id_apply _ _ _ _ _
  rw [←he]
  apply closure_minimal _ (isClosed_closure.preimage I.inv.property) hx
  exact fun _ h' ↦ subset_closure h'

end ScottishTwentyFive.Eventual.Rigid
end
