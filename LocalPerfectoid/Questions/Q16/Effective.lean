module

public import LocalPerfectoid.Questions.Q16.RelationPullback
public import Mathlib.CategoryTheory.EffectiveEpi.Basic

/-! # Effective epimorphic atlases of v-sheaves -/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Support.Perf

open TauCeti CategoryTheory Limits Site Set Opposite

variable {p : ℕ} [Fact p.Prime] {X : Aff p} {Y W : Sheaf (vTopology p) (Type 1)}
    {ι : Type} {A : ι → Aff p} {v : ∀ i, vRep p (A i) ⟶ Y}

theorem value_post (a : vRep p X ⟶ Y) (m : Y ⟶ W) :
    value (a ≫ m) = m.hom.app (op X) (value a) := by
  unfold value
  rw [Equiv.trans_apply, Equiv.trans_apply, Adjunction.homEquiv_naturality_right]
  rfl

theorem Covers.lift_test (c : Covers A v) (e : ∀ i, vRep p (A i) ⟶ W)
    (h : ∀ {Z : Sheaf (vTopology p) (Type 1)} i j (u : Z ⟶ vRep p (A i)) (w : Z ⟶ vRep p (A j)),
      u ≫ v i = w ≫ v j → u ≫ e i = w ≫ e j) (x : vRep p X ⟶ Y) :
    ∃! y : vRep p X ⟶ W, ∀ (T : Aff p) (t : T ⟶ X) i (g : T ⟶ A i),
      vMap p t ≫ x = vMap p g ≫ v i → vMap p t ≫ y = vMap p g ≫ e i := by
  obtain ⟨J, hJ, Z, q, hq, hc⟩ := c X x
  choose l g hg using hq
  have cover : Sieve.ofArrows _ q ∈ vTopology p X :=
    (cover_iff _ _).mpr ⟨J, hJ, Z, q, fun i ↦ ⟨_, 𝟙 _, q i, Presieve.ofArrows.mk i,
      Category.id_comp _⟩, hc⟩
  have hh : ∀ i j (U : Aff p) (a : U ⟶ Z i) (b : U ⟶ Z j), a ≫ q i = b ≫ q j →
      vMap p a ≫ vMap p (g i) ≫ e (l i) = vMap p b ≫ vMap p (g j) ≫ e (l j) := by
    intro i j U a b hab
    rw [← Category.assoc, ← Category.assoc]
    apply h
    unfold vMap at hg ⊢
    rw [Category.assoc, Category.assoc, ← hg i, ← hg j, section_comp_assoc, section_comp_assoc, hab]
  obtain ⟨y, hy, hy'⟩ := Site.extend q cover (fun i ↦ vMap p (g i) ≫ e (l i)) hh
  refine ⟨y, ?_, fun z hz ↦ hy' z (fun i ↦ hz (Z i) (q i) (l i) (g i) (hg i))⟩
  intro T t i a ha
  obtain ⟨K, hK, B, f, hf, hc'⟩ := Site.finite_of_mem (underlying p)
    ((vTopology p).pullback_stable t cover)
  have cov : Sieve.ofArrows _ f ∈ vTopology p T :=
    (cover_iff _ _).mpr ⟨K, hK, B, f, fun k ↦ ⟨_, 𝟙 _, f k, Presieve.ofArrows.mk k,
      Category.id_comp _⟩, hc'⟩
  apply Site.cover_ext f cov
  intro k
  obtain ⟨U, b, u, hu, hb⟩ := hf k
  obtain ⟨j⟩ := hu
  unfold vMap at ha hg ⊢
  rw [section_comp_assoc, ← hb, ← section_comp_assoc, hy j, ← Category.assoc, ← Category.assoc]
  apply h
  rw [Category.assoc, Category.assoc, ← hg j, ← ha, section_comp_assoc, section_comp_assoc, hb]

theorem Covers.descend (c : Covers A v) (e : ∀ i, vRep p (A i) ⟶ W)
    (h : ∀ {Z : Sheaf (vTopology p) (Type 1)} i j (u : Z ⟶ vRep p (A i)) (w : Z ⟶ vRep p (A j)),
      u ≫ v i = w ≫ v j → u ≫ e i = w ≫ e j) :
    ∃! m : Y ⟶ W, ∀ i, v i ≫ m = e i := by
  have hh := fun (X : Aff p) (x : vRep p X ⟶ Y) ↦ c.lift_test e h x
  unfold ExistsUnique at hh
  choose y hy hy' using hh
  have hn (X T : Aff p) (s : T ⟶ X) (x : vRep p X ⟶ Y) :
      vMap p s ≫ y X x = y T (vMap p s ≫ x) := by
    apply hy'
    intro U t i g hg
    unfold vMap at hg ⊢
    rw [section_comp_assoc] at hg ⊢
    exact hy X x U (t ≫ s) i g hg
  let d : Y.obj ⟶ W.obj := {
    app := fun X ↦ TypeCat.ofHom (fun b ↦ value (y X.unop (value.symm b)))
    naturality := by
      intro X T f
      apply ConcreteCategory.hom_ext
      intro x
      change value (y T.unop (value.symm (Y.obj.map f x))) =
        W.obj.map f (value (y X.unop (value.symm x)))
      have he : value.symm (Y.obj.map f x) = vMap p f.unop ≫ value.symm x := by
        apply value.injective
        rw [Equiv.apply_symm_apply, value_comp, Equiv.apply_symm_apply]
        rfl
      rw [he, ← hn, value_comp]
      rfl }
  let m : Y ⟶ W := ⟨d⟩
  have hm (X : Aff p) (x : vRep p X ⟶ Y) : x ≫ m = y X x := by
    apply value.injective
    rw [value_post]
    change value (y X (value.symm (value x))) = _
    rw [Equiv.symm_apply_apply]
  refine ⟨m, ?_, ?_⟩
  · intro i
    have he := hy _ (v i) _ (𝟙 _) i (𝟙 _) rfl
    unfold vMap at he
    rw [section_id, Category.id_comp, Category.id_comp] at he
    exact (hm _ _).trans he
  · intro b hb
    ext X x
    let a : vRep p X.unop ⟶ Y := value.symm x
    have h' : a ≫ b = a ≫ m := by
      rw [hm]
      apply hy'
      intro T t i g hg
      rw [← Category.assoc, hg, Category.assoc, hb]
    have he := congrArg value h'
    rw [value_post, value_post] at he
    unfold a at he
    rwa [Equiv.apply_symm_apply] at he

theorem Covers.effective (c : Covers A v) :
    EffectiveEpiFamily (fun i ↦ vRep p (A i)) v where
  effectiveEpiFamily := ⟨{
    desc := fun e h ↦ (c.descend e h).exists.choose
    fac := fun e h ↦ (c.descend e h).exists.choose_spec
    uniq := fun e h _ hm ↦ (c.descend e h).unique hm (c.descend e h).exists.choose_spec
  }⟩

/-- The atlas is an effective epimorphic family in the category of
v-sheaves, and its pairwise pullbacks are perfectoid and pro-étale
over each chart. -/
theorem Diamond.effective (h : Diamond Y) :
    ∃ (ι : Type) (A : ι → Aff p) (v : ∀ i, vRep p (A i) ⟶ Y),
      EffectiveEpiFamily (fun i ↦ vRep p (A i)) v ∧
      ∀ i j, ∃ (R : AdicSpace.{0}) (s : R ⟶ (A i).space) (t : R ⟶ (A j).space),
        ProEtale (B := A i) s ∧ ProEtale (B := A j) t ∧
        IsPullback ((space p).map s) ((space p).map t) (v i) (v j) := by
  obtain ⟨ι, A, v, c, hv⟩ := h
  exact ⟨ι, A, v, c.effective, fun i j ↦ (hv i j).pullback⟩

end ScottishSixteen.Support.Perf
end
