module
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.GlueMorphisms

/-! # Reconstructing a sheafy pre-adic space from the same analytic charts -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Model

open TauCeti TauCeti.PreAdicSpace CategoryTheory CategoryTheory.Limits TopologicalSpace

variable {X Y : PreAdicSpace.{0}} {I : Type} {V : I → PreAdicSpace.{0}}
    (w : ∀ i, V i ⟶ X) [∀ i, IsOpenImmersion (w i)]
    (g : ∀ i, V i ⟶ Y)

theorem assemble_hom (hX : isSheafy X) (hw : ∀ x : X, ∃ i, x ∈ Set.range (w i).base)
    (hc : ∀ (i j) {Z : PreAdicSpace.{0}}, isSheafy Z → ∀ (k : Z ⟶ V i) (l : Z ⟶ V j),
      k ≫ w i = l ≫ w j → k ≫ g i = l ≫ g j) :
    ∃ f : X ⟶ Y, ∀ i, w i ≫ f = g i := by
  let U : I → Opens X := fun i ↦
    ⟨Set.range (w i).base, (w i).isOpenEmbedding.isOpenMap.isOpen_range⟩
  have hU : ⨆ i, U i = ⊤ := eq_top_iff.mpr fun x _ ↦ Opens.mem_iSup.mpr (hw x)
  let e := fun i ↦ IsOpenImmersion.isoRestrictOfRangeEq (w i) (O := U i) rfl
  let f (i) := (e i).inv ≫ g i
  have h (i j : I) :
      pullback.fst (X.ofRestrict (U i).isOpenEmbedding) (X.ofRestrict (U j).isOpenEmbedding) ≫
        f i = pullback.snd _ _ ≫ f j := by
    have hZ : isSheafy (pullback (X.ofRestrict (U i).isOpenEmbedding)
        (X.ofRestrict (U j).isOpenEmbedding)) :=
      isSheafy_of_isOpenImmersion hX (pullback.fst (X.ofRestrict (U i).isOpenEmbedding)
          (X.ofRestrict (U j).isOpenEmbedding) ≫ X.ofRestrict (U i).isOpenEmbedding)
    unfold f
    rw [← Category.assoc, ← Category.assoc]
    apply hc i j hZ
    unfold e
    rw [Category.assoc, Category.assoc, IsOpenImmersion.isoRestrictOfRangeEq_inv_comp,
      IsOpenImmersion.isoRestrictOfRangeEq_inv_comp, pullback.condition]
  refine ⟨glueMorphisms hX U hU f h, fun i ↦ ?_⟩
  have he : (e i).hom ≫ X.ofRestrict (U i).isOpenEmbedding = w i :=
    IsOpenImmersion.isoRestrictOfRangeEq_hom_ofRestrict _ _
  rw [← he, Category.assoc, ofRestrict_glueMorphisms]
  exact (e i).hom_inv_id_assoc _

/-- Gluing two families of charts needs compatibility only in one direction.
The reverse compatibility follows by lifting through an open immersion
and cancelling the other one. -/
theorem atlas_iso [∀ i, IsOpenImmersion (g i)] (hX : isSheafy X) (hY : isSheafy Y)
    (hw : ∀ x : X, ∃ i, x ∈ Set.range (w i).base)
    (e : X ≃ₜ Y) (he : ∀ i x, e ((w i).base x) = (g i).base x)
    (hc : ∀ (i j) {Z : PreAdicSpace.{0}}, isSheafy Z → ∀ (k : Z ⟶ V i) (l : Z ⟶ V j),
      k ≫ w i = l ≫ w j → k ≫ g i = l ≫ g j) :
    ∃ f : X ≅ Y, (∀ i, w i ≫ f.hom = g i) ∧ ∀ x : X, f.hom.base x = e x := by
  have hg (y : Y) : ∃ i, y ∈ Set.range (g i).base := by
    obtain ⟨x, rfl⟩ := e.surjective y
    obtain ⟨i, z, rfl⟩ := hw x
    exact ⟨i, z, (he i z).symm⟩
  obtain ⟨f, hf⟩ := assemble_hom w g hX hw hc
  have hback (i j) {Z : PreAdicSpace.{0}} (hZ : isSheafy Z) (k : Z ⟶ V i) (l : Z ⟶ V j)
      (h : k ≫ g i = l ≫ g j) : k ≫ w i = l ≫ w j := by
    have hs : Set.range (k ≫ w i).base ⊆ Set.range (w j).base := by
      rintro _ ⟨x, rfl⟩
      refine ⟨l.base x, e.injective ?_⟩
      change e ((w j).base (l.base x)) = e ((w i).base (k.base x))
      rw [he, he]
      exact congrArg (fun a ↦ a.base x) h.symm
    let t := IsOpenImmersion.lift (w j) (k ≫ w i) hs
    have ht : t ≫ w j = k ≫ w i := IsOpenImmersion.lift_fac _ _ _
    have htl : t = l := (cancel_mono (g j)).mp ((hc j i hZ t k ht).trans h)
    exact ht.symm.trans (by rw [htl])
  obtain ⟨r, hr⟩ := assemble_hom g w hY hg hback
  have hf₁ : f ≫ r = 𝟙 X := by
    apply hom_ext_of_jointly_surjective hX w hw
    intro i
    rw [← Category.assoc, hf, hr, Category.comp_id]
  have hf₂ : r ≫ f = 𝟙 Y := by
    apply hom_ext_of_jointly_surjective hY g hg
    intro i
    rw [← Category.assoc, hr, hf, Category.comp_id]
  refine ⟨⟨f, r, hf₁, hf₂⟩, hf, fun x ↦ ?_⟩
  obtain ⟨i, z, rfl⟩ := hw x
  exact (congrArg (fun a ↦ a.base z) (hf i)).trans (he i z).symm

end ScottishTwentyFive.Eventual.Model
end
