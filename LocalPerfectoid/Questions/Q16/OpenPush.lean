module

public import LocalPerfectoid.Questions.Q16.OpenSite

/-! # Descent along open covers after restriction to perfectoid tests

A union of two open subspaces computes a pushout in v-sheaves. The map
from the pointwise presheaf pushout is monic by the pullback and adhesive
properties. Local surjectivity uses affinoid perfectoid neighbourhoods on
the source of each test map.
-/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Support.Perf

open TauCeti TauCeti.PreAdicSpace.IsOpenImmersion CategoryTheory Limits Opposite TopologicalSpace

variable (p : ℕ) [Fact p.Prime]

abbrev tests : AdicSpace.{0} ⥤ (Aff p)ᵒᵖ ⥤ Type 1 :=
  uliftYoneda.{1} ⋙ (CategoryTheory.Functor.whiskeringLeft _ _ _).obj (Perf.forget p).op

abbrev space : AdicSpace.{0} ⥤ Sheaf (vTopology p) (Type 1) :=
  tests p ⋙ Site.sheaf (vTopology p)

variable {X U V Z : AdicSpace.{0}} {a : Z ⟶ U} {b : Z ⟶ V} {i : U ⟶ X} {j : V ⟶ X}

theorem local_section {M : (Aff p)ᵒᵖ ⥤ Type 1} (f : M ⟶ (tests p).obj X)
    (h : (tests p).obj U ⟶ M) (he : h ≫ f = (tests p).map i)
    [TauCeti.PreAdicSpace.IsOpenImmersion i.hom]
    {A : Aff p} (u : A.space ⟶ X) (x : A.space.obj) (hx : u.hom.base x ∈ Set.range i.hom.base) :
    ∃ W : Opens A.space.obj, x ∈ W ∧ ∀ B : Aff p, ∀ g : B ⟶ A,
      Set.range (show B.space ⟶ A.space from g).hom.base ⊆ (W : Set A.space.obj) →
      Presheaf.imageSieve f (U := A) ⟨u⟩ g := by
  let W : Opens A.space.obj := ⟨u.hom.base ⁻¹' Set.range i.hom.base,
    i.hom.isOpenEmbedding.isOpen_range.preimage u.hom.base.hom.continuous⟩
  refine ⟨W, hx, ?_⟩
  intro B g hg
  let v := (Perf.forget p).map g ≫ u
  have hv : Set.range v.hom.base ⊆ Set.range i.hom.base := by
    rintro _ ⟨z, rfl⟩
    exact hg ⟨z, rfl⟩
  let k : B.space ⟶ U := ObjectProperty.homMk (lift _ _ hv)
  have hk : k ≫ i = v := ObjectProperty.hom_ext _ (lift_fac _ _ hv)
  refine ⟨h.app (op B) ⟨k⟩, ?_⟩
  have ht := ConcreteCategory.congr_hom (NatTrans.congr_app he (op B))
    (show ((tests p).obj U).obj (op B) from ⟨k⟩)
  refine ht.trans ?_
  apply ULift.ext
  exact hk

theorem open_pushout (sq : IsPullback a b i j)
    [TauCeti.PreAdicSpace.IsOpenImmersion i.hom] [TauCeti.PreAdicSpace.IsOpenImmersion j.hom]
    (hc : ∀ x : X.obj, x ∈ Set.range i.hom.base ∨ x ∈ Set.range j.hom.base) :
    IsPushout ((space p).map a) ((space p).map b) ((space p).map i) ((space p).map j) := by
  have h := sq.map (tests p)
  let H := IsPushout.of_hasPushout ((tests p).map a) ((tests p).map b)
  let f := H.desc _ _ h.w
  have hm : Mono f := H.desc_mono_of_isPullback h
  have h₁ : Presheaf.IsLocallyInjective (vTopology p) f :=
    Presheaf.isLocallyInjective_of_injective _ f (fun Y ↦ injective_of_mono (f.app Y))
  have h₂ : Presheaf.IsLocallySurjective (vTopology p) f := by
    constructor
    intro A t B g
    rw [Presheaf.pullback_imageSieve]
    apply local_cover
    intro x
    let u := (((tests p).obj X).map g.op t).down
    rcases hc (u.hom.base x) with hx | hx
    · exact local_section p f _ (H.inl_desc _ _ h.w) u x hx
    · exact local_section p f _ (H.inr_desc _ _ h.w) u x hx
  let L := Site.sheaf (vTopology p)
  have : IsIso (L.map f) := ((vTopology p).W_iff f).mp ((vTopology p).W_of_isLocallyBijective f)
  refine (H.map L).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (asIso (L.map f))
    (by simp; rfl) (by simp; rfl) ?_ ?_
  · rw [asIso_hom, ← L.map_comp, Iso.refl_hom, Category.id_comp]
    exact congrArg L.map (H.inl_desc _ _ h.w)
  · rw [asIso_hom, ← L.map_comp, Iso.refl_hom, Category.id_comp]
    exact congrArg L.map (H.inr_desc _ _ h.w)

theorem space_ext {Y : Sheaf (vTopology p) (Type 1)}
    (u v : (space p).obj X ⟶ Y)
    (h : ∀ (W : Aff p) (g : W.space ⟶ X), (space p).map g ≫ u = (space p).map g ≫ v) :
    u = v := by
  let adj := sheafificationAdjunction (vTopology p) (Type 1)
  apply (adj.homEquiv _ _).injective
  ext W x
  let g := x.down
  have he := congrArg (adj.homEquiv ((tests p).obj W.unop.space) Y) (h W.unop g)
  change adj.homEquiv _ _ ((presheafToSheaf (vTopology p) (Type 1)).map ((tests p).map g) ≫ u) =
    adj.homEquiv _ _ ((presheafToSheaf (vTopology p) (Type 1)).map ((tests p).map g) ≫ v) at he
  rw [adj.homEquiv_naturality_left, adj.homEquiv_naturality_left] at he
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app he W)
    (show ((tests p).obj W.unop.space).obj W from ⟨𝟙 W.unop.space⟩)
  change (adj.homEquiv _ _ u).app W ⟨𝟙 _ ≫ g⟩ = (adj.homEquiv _ _ v).app W ⟨𝟙 _ ≫ g⟩ at e
  rwa [Category.id_comp] at e

end ScottishSixteen.Support.Perf
end
