module

public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.GlueMorphisms
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Adic

/-! # Gluing morphisms and isomorphisms over two open subspaces -/

@[expose] public section
noncomputable section

namespace ScottishEighteen.Patch

open TauCeti TauCeti.PreAdicSpace CategoryTheory CategoryTheory.Limits TopologicalSpace
open TauCeti.PreAdicSpace.IsOpenImmersion

section Binary

variable {X Y L R I : PreAdicSpace.{0}} {a : L ⟶ X} {b : R ⟶ X}
  {c : L ⟶ Y} {d : R ⟶ Y} {u : I ⟶ L} {v : I ⟶ R}

structure Overlap (a : L ⟶ X) (b : R ⟶ X) (u : I ⟶ L) (v : I ⟶ R) : Prop where
  comm : u ≫ a = v ≫ b
  image : Set.range (u ≫ a).base = Set.range a.base ∩ Set.range b.base

theorem Overlap.agree [IsOpenImmersion a] [IsOpenImmersion b] [IsOpenImmersion u]
    (H : Overlap a b u v) (h : u ≫ c = v ≫ d) {W : PreAdicSpace.{0}}
    (f : W ⟶ L) (g : W ⟶ R) (hfg : f ≫ a = g ≫ b) : f ≫ c = g ≫ d := by
  have hr : Set.range (f ≫ a).base ⊆ Set.range (u ≫ a).base := by
    rw [H.image]
    apply Set.subset_inter
    · rintro _ ⟨x, rfl⟩
      exact ⟨f.base x, (comp_base_apply _ _ _).symm⟩
    · rw [hfg]
      rintro _ ⟨x, rfl⟩
      exact ⟨g.base x, (comp_base_apply _ _ _).symm⟩
  let e := lift (u ≫ a) (f ≫ a) hr
  have he : e ≫ u ≫ a = f ≫ a := lift_fac _ _ _
  have hf : e ≫ u = f := (cancel_mono a).mp (by rw [Category.assoc, he])
  have hg : e ≫ v = g := (cancel_mono b).mp (by rw [Category.assoc, ← H.comm, he, hfg])
  rw [← hf, ← hg, Category.assoc, Category.assoc, h]

theorem binary_ext (hx : isSheafy X) [IsOpenImmersion a] [IsOpenImmersion b]
    (hcov : Set.range a.base ∪ Set.range b.base = Set.univ)
    {f g : X ⟶ Y} (hl : a ≫ f = a ≫ g) (hr : b ≫ f = b ≫ g) : f = g := by
  let V : Bool → PreAdicSpace.{0} := fun i ↦ cond i L R
  let w : ∀ i, V i ⟶ X := Bool.rec b a
  have hi : ∀ i, IsOpenImmersion (w i) := by
    rintro (_ | _)
    · exact inferInstanceAs (IsOpenImmersion b)
    · exact inferInstanceAs (IsOpenImmersion a)
  refine @hom_ext_of_jointly_surjective X Y hx Bool V w hi ?_ f g ?_
  · intro x
    have h : x ∈ Set.range a.base ∪ Set.range b.base := hcov.symm ▸ Set.mem_univ x
    rcases h with ⟨z, hz⟩ | ⟨z, hz⟩
    · exact ⟨true, z, hz⟩
    · exact ⟨false, z, hz⟩
  · rintro (_ | _)
    · exact hr
    · exact hl

theorem Overlap.glue (hx : isSheafy X) [IsOpenImmersion a] [IsOpenImmersion b]
    [IsOpenImmersion u] (H : Overlap a b u v)
    (hcov : Set.range a.base ∪ Set.range b.base = Set.univ)
    (h : u ≫ c = v ≫ d) :
    ∃ f : X ⟶ Y, a ≫ f = c ∧ b ≫ f = d := by
  let U : Bool → Opens X := fun i ↦ cond i
    ⟨Set.range a.base, a.isOpenEmbedding.isOpenMap.isOpen_range⟩
    ⟨Set.range b.base, b.isOpenEmbedding.isOpenMap.isOpen_range⟩
  have ho : ⨆ i, U i = ⊤ := by
    refine eq_top_iff.mpr fun x _ ↦ Opens.mem_iSup.mpr ?_
    have hh : x ∈ Set.range a.base ∪ Set.range b.base := hcov.symm ▸ Set.mem_univ x
    exact hh.elim (fun z ↦ ⟨true, z⟩) (fun z ↦ ⟨false, z⟩)
  let i₁ := X.ofRestrict (U true).isOpenEmbedding
  let i₂ := X.ofRestrict (U false).isOpenEmbedding
  have h₁ : Set.range a.base = Set.range i₁.base := by
    ext x
    exact ⟨fun h ↦ ⟨⟨x, h⟩, rfl⟩, fun ⟨z, hz⟩ ↦ hz ▸ z.property⟩
  have h₂ : Set.range b.base = Set.range i₂.base := by
    ext x
    exact ⟨fun h ↦ ⟨⟨x, h⟩, rfl⟩, fun ⟨z, hz⟩ ↦ hz ▸ z.property⟩
  let e₁ := isoOfRangeEq a i₁ h₁
  let e₂ := isoOfRangeEq b i₂ h₂
  let m : ∀ i, X.restrict (U i).isOpenEmbedding ⟶ Y :=
    Bool.rec (e₂.inv ≫ d) (e₁.inv ≫ c)
  have hcross {W : PreAdicSpace.{0}} (f : W ⟶ _) (g : W ⟶ _)
      (hfg : f ≫ i₁ = g ≫ i₂) : f ≫ m true = g ≫ m false := by
    change f ≫ e₁.inv ≫ c = g ≫ e₂.inv ≫ d
    rw [← Category.assoc, ← Category.assoc]
    apply H.agree h
    rw [Category.assoc, Category.assoc, show e₁.inv ≫ a = i₁ from isoOfRangeEq_inv_comp ..,
      show e₂.inv ≫ b = i₂ from isoOfRangeEq_inv_comp .., hfg]
  have hh : ∀ i j, pullback.fst (X.ofRestrict (U i).isOpenEmbedding)
      (X.ofRestrict (U j).isOpenEmbedding) ≫ m i = pullback.snd _ _ ≫ m j := by
    rintro (_ | _) (_ | _)
    · rw [(cancel_mono i₂).mp pullback.condition]
    · exact (hcross _ _ pullback.condition.symm).symm
    · exact hcross _ _ pullback.condition
    · rw [(cancel_mono i₁).mp pullback.condition]
  let f := glueMorphisms hx U ho m hh
  refine ⟨f, ?_, ?_⟩
  · have hm : i₁ ≫ f = e₁.inv ≫ c := ofRestrict_glueMorphisms hx U ho m hh true
    rw [← show e₁.hom ≫ i₁ = a from isoOfRangeEq_hom_comp .., Category.assoc, hm,
      Iso.hom_inv_id_assoc]
  · have hm : i₂ ≫ f = e₂.inv ≫ d := ofRestrict_glueMorphisms hx U ho m hh false
    rw [← show e₂.hom ≫ i₂ = b from isoOfRangeEq_hom_comp .., Category.assoc, hm,
      Iso.hom_inv_id_assoc]

theorem Overlap.iso (hx : isSheafy X) (hy : isSheafy Y)
    [IsOpenImmersion a] [IsOpenImmersion b] [IsOpenImmersion c] [IsOpenImmersion d]
    [IsOpenImmersion u] (H : Overlap a b u v) (G : Overlap c d u v)
    (hcov : Set.range a.base ∪ Set.range b.base = Set.univ)
    (hcov' : Set.range c.base ∪ Set.range d.base = Set.univ) :
    ∃ f : X ≅ Y, a ≫ f.hom = c ∧ b ≫ f.hom = d := by
  obtain ⟨f, h₁, h₂⟩ := H.glue hx hcov G.comm
  obtain ⟨g, k₁, k₂⟩ := G.glue hy hcov' H.comm
  refine ⟨⟨f, g, binary_ext hx hcov ?_ ?_, binary_ext hy hcov' ?_ ?_⟩, h₁, h₂⟩
  · rw [← Category.assoc, h₁, k₁, Category.comp_id]
  · rw [← Category.assoc, h₂, k₂, Category.comp_id]
  · rw [← Category.assoc, k₁, h₁, Category.comp_id]
  · rw [← Category.assoc, k₂, h₂, Category.comp_id]

theorem range_comp {Z : PreAdicSpace.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Set.range (f ≫ g).base = g.base '' Set.range f.base := by
  rw [← Set.range_comp]
  exact congrArg Set.range (funext (comp_base_apply _ _))

theorem range_factor {Z : PreAdicSpace.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsOpenImmersion g] :
    Set.range f.base = g.base ⁻¹' Set.range (f ≫ g).base := by
  rw [range_comp, Set.preimage_image_eq _ g.isOpenEmbedding.injective]

theorem Overlap.open_map (hx : isSheafy X) (hy : isSheafy Y)
    [IsOpenImmersion a] [IsOpenImmersion b] [IsOpenImmersion c] [IsOpenImmersion d]
    [IsOpenImmersion u] (H : Overlap a b u v) (G : Overlap c d u v)
    (hcov : Set.range a.base ∪ Set.range b.base = Set.univ) :
    ∃ f : X ⟶ Y, IsOpenImmersion f ∧ a ≫ f = c ∧ b ≫ f = d ∧
      Set.range f.base = Set.range c.base ∪ Set.range d.base := by
  let O : Opens Y := ⟨Set.range c.base ∪ Set.range d.base,
    c.isOpenEmbedding.isOpenMap.isOpen_range.union d.isOpenEmbedding.isOpenMap.isOpen_range⟩
  let j := Y.ofRestrict O.isOpenEmbedding
  have hj : Set.range j.base = Set.range c.base ∪ Set.range d.base := by
    ext y
    exact ⟨fun ⟨z, hz⟩ ↦ hz ▸ z.property, fun h ↦ ⟨⟨y, h⟩, rfl⟩⟩
  have hc : Set.range c.base ⊆ Set.range j.base := hj.ge.trans' Set.subset_union_left
  have hd : Set.range d.base ⊆ Set.range j.base := hj.ge.trans' Set.subset_union_right
  let c' := lift j c hc
  let d' := lift j d hd
  have ec : c' ≫ j = c := lift_fac _ _ _
  have ed : d' ≫ j = d := lift_fac _ _ _
  have hc' : Set.range c'.base = j.base ⁻¹' Set.range c.base := by
    rw [range_factor c' j, ec]
  have hd' : Set.range d'.base = j.base ⁻¹' Set.range d.base := by
    rw [range_factor d' j, ed]
  have hcov' : Set.range c'.base ∪ Set.range d'.base = Set.univ := by
    rw [hc', hd', ← Set.preimage_union, ← hj]
    exact Set.eq_univ_of_forall fun x ↦ Set.mem_range_self x
  have G' : Overlap c' d' u v := by
    constructor
    · rw [← cancel_mono j, Category.assoc, Category.assoc, ec, ed, G.comm]
    · rw [range_factor (u ≫ c') j, Category.assoc, ec, G.image, Set.preimage_inter, hc', hd']
  obtain ⟨e, he, hf⟩ := H.iso hx (isSheafy_restrict O.isOpenEmbedding hy) G' hcov hcov'
  refine ⟨e.hom ≫ j, inferInstance, ?_, ?_, ?_⟩
  · rw [← Category.assoc, he, ec]
  · rw [← Category.assoc, hf, ed]
  · rw [← hj]
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨e.hom.base x, (comp_base_apply _ _ _).symm⟩
    · rintro ⟨x, rfl⟩
      refine ⟨e.inv.base x, ?_⟩
      rw [comp_base_apply, ← comp_base_apply e.inv e.hom, e.inv_hom_id, id_base_apply]

end Binary

end ScottishEighteen.Patch
end
