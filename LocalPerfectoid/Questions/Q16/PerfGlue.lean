module
public import LocalPerfectoid.Questions.Q16.PerfLocal

/-! # Extension of compatible morphisms from affinoid perfectoid tests -/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Support.Perf.Space
open CategoryTheory Limits TauCeti TauCeti.PreAdicSpace.IsOpenImmersion TopologicalSpace

variable {p : ℕ} [Fact p.Prime] (T : Space p) (R : AdicSpace.{0})

/-- The affinoid perfectoid tests are dense for maps to arbitrary adic
spaces. The proof only uses open covers and adic-space gluing. -/
theorem extend (F : ∀ (X : Aff p), (X.space ⟶ T.adic) → (X.space ⟶ R))
    (hF : ∀ (X Y : Aff p) (a : X.space ⟶ T.adic) (g : Y.space ⟶ X.space),
      g ≫ F X a = F Y (g ≫ a)) :
    ∃! f : T.adic ⟶ R, ∀ (X : Aff p) (a : X.space ⟶ T.adic), a ≫ f = F X a := by
  choose X i hi hc using T.cover
  let U (t : T.adic.obj) : Opens T.adic.obj :=
    ⟨Set.range (i t).hom.base, (i t).hom.isOpenEmbedding.isOpen_range⟩
  have hU : ⨆ t, U t = ⊤ := top_unique (fun t _ ↦ Opens.mem_iSup.mpr ⟨t, hc t⟩)
  let e (t : T.adic.obj) := T.adic.obj.ofRestrict (U t).isOpenEmbedding
  have he (t) : Set.range (e t).base = U t := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩; exact x.property
    · intro h; exact ⟨⟨y, h⟩, rfl⟩
  have ht (t) : Set.range (e t).base ⊆ Set.range (i t).hom.base := (he t).subset
  let l (t) := lift (i t).hom (e t) (ht t)
  have hl (t) : l t ≫ (i t).hom = e t := lift_fac _ _ (ht t)
  let k (t) := l t ≫ (F _ (i t)).hom
  have hk (t) (Y : Aff p) (g : Y.space.obj ⟶ _) :
      g ≫ k t = (F Y (ObjectProperty.homMk (g ≫ e t))).hom := by
    unfold k
    rw [← Category.assoc]
    have h := congrArg (fun a ↦ a.hom) (hF _ Y (i t) (ObjectProperty.homMk (g ≫ l t)))
    have h' : (ObjectProperty.homMk (g ≫ l t) : Y.space ⟶ (X t).space) ≫ i t =
        ObjectProperty.homMk (g ≫ e t) := ObjectProperty.hom_ext _ (by
      change (g ≫ l t) ≫ (i t).hom = _
      rw [Category.assoc, hl]
      rfl)
    rw [h'] at h
    exact h
  have hcompat (s t) :
      pullback.fst (e s) (e t) ≫ k s = pullback.snd (e s) (e t) ≫ k t := by
    apply ext_open (R := R) T (pullback.fst (e s) (e t) ≫ e s)
    intro Y g
    rw [← Category.assoc g _ (k s), ← Category.assoc g _ (k t), hk, hk,
      Category.assoc, Category.assoc, pullback.condition]
  let f : T.adic ⟶ R := ObjectProperty.homMk
    (PreAdicSpace.glueMorphisms T.adic.property.isSheafy U hU k hcompat)
  have hf (t) : e t ≫ f.hom = k t :=
    PreAdicSpace.ofRestrict_glueMorphisms T.adic.property.isSheafy U hU k hcompat t
  have H (A : Aff p) (a : A.space ⟶ T.adic) : a ≫ f = F A a := by
    apply ObjectProperty.hom_ext
    apply PreAdicSpace.hom_ext_of_forall_exists_isOpenImmersion A.space.property.isSheafy
    intro x
    let t := a.hom.base x
    let W : Opens A.space.obj :=
      ⟨a.hom.base ⁻¹' U t, (U t).isOpen.preimage a.hom.base.hom.continuous⟩
    obtain ⟨Y, g, hg, hx, hg'⟩ := rational_immersion A W x (hc t)
    let b : Y.space ⟶ A.space := g
    have hv : Set.range (b.hom ≫ a.hom).base ⊆ Set.range (e t).base := by
      rw [he]
      rintro _ ⟨y, rfl⟩
      exact hg' ⟨y, rfl⟩
    let v := lift (e t) _ hv
    have hw : v ≫ e t = b.hom ≫ a.hom := lift_fac _ _ hv
    refine ⟨_, b.hom, hg, hx, ?_⟩
    change b.hom ≫ a.hom ≫ f.hom = b.hom ≫ (F A a).hom
    rw [← Category.assoc, ← hw, Category.assoc, hf, hk, hw]
    exact congrArg (fun z ↦ z.hom) (hF A Y a b).symm
  exact ⟨f, H, fun _ h ↦ ext_affine T (fun A a ↦ (h A a).trans (H A a).symm)⟩

end ScottishSixteen.Support.Perf.Space
end
