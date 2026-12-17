module

public import LocalPerfectoid.Questions.Q16.ChangeSite
public import Mathlib.CategoryTheory.EffectiveEpi.Basic

/-! # Pro-étale equivalence relations on an affinoid atlas

We use an effective epimorphic family of affinoid charts. For each
two charts we ask that their kernel relation on affinoid perfectoid
tests be represented by a perfectoid space with pro-étale projections.
Local lifts follow from the quotient property.
-/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Support.Perf.Etale

open TauCeti CategoryTheory Limits Site Set Opposite

variable {p : ℕ} [Fact p.Prime] {A B : Aff p} {Y : Sheaf (proTopology p) (Type 1)}

/-- The pairwise kernel relation of two charts, on the pro-étale site. -/
def Kernel (v : pRep p A ⟶ Y) (w : pRep p B ⟶ Y) : Prop :=
  ∃ (R : AdicSpace.{0}) (s : R ⟶ A.space) (t : R ⟶ B.space),
    ProEtale (B := A) s ∧ ProEtale (B := B) t ∧
    (∀ (X : Aff p) (g : X.space ⟶ R),
      pMap p (X := X) (Y := A) (show X.space ⟶ A.space from g ≫ s) ≫ v =
        pMap p (X := X) (Y := B) (show X.space ⟶ B.space from g ≫ t) ≫ w) ∧
    ∀ (X : Aff p) (a : X ⟶ A) (b : X ⟶ B), pMap p a ≫ v = pMap p b ≫ w →
      ∃! g : X.space ⟶ R, g ≫ s = (Perf.forget p).map a ∧ g ≫ t = (Perf.forget p).map b

/-- Scholze, Étale cohomology of diamonds, Definitions 11.1 and 11.2,
in the affinoid basis form. The equivalence relation has the kernel
condition on actual test arrows, before sheafification. -/
def Diamond (Y : Sheaf (proTopology p) (Type 1)) : Prop :=
  ∃ (ι : Type) (A : ι → Aff p) (v : ∀ i, pRep p (A i) ⟶ Y),
    EffectiveEpiFamily (fun i ↦ pRep p (A i)) v ∧ ∀ i j, Kernel (v i) (v j)

theorem Kernel.of_v {v : pRep p A ⟶ Y} {w : pRep p B ⟶ Y}
    {Z : Sheaf (vTopology p) (Type 1)} {s : vRep p A ⟶ Z} {t : vRep p B ⟶ Z}
    (h : ∀ (X : Aff p) (a : X ⟶ A) (b : X ⟶ B),
      pMap p a ≫ v = pMap p b ≫ w ↔ vMap p a ≫ s = vMap p b ≫ t)
    (hk : DiamondRelation s t) : Kernel v w := by
  obtain ⟨R, l, r, hl, hr, f, g⟩ := hk
  exact ⟨R, l, r, hl, hr, fun X u ↦ (h X _ _).mpr (f X u), fun X a b he ↦ g X a b ((h X a b).mp he)⟩

theorem pushout_effective {C : Type*} [Category* C] {X Y W : C} {f g : W ⟶ X}
    {v : Bool → (X ⟶ Y)} (sq : IsPushout f g (v false) (v true)) :
    EffectiveEpiFamily (fun _ : Bool ↦ X) v := by
  refine ⟨⟨⟨fun e h ↦ sq.desc (e false) (e true) (h false true f g sq.w), ?_, ?_⟩⟩⟩
  · intro Z e h i
    cases i
    · exact sq.inl_desc _ _ _
    · exact sq.inr_desc _ _ _
  · intro Z e h m hm
    exact sq.hom_ext ((hm false).trans (sq.inl_desc _ _ _).symm)
      ((hm true).trans (sq.inr_desc _ _ _).symm)

variable {ι : Type} {T : ι → Aff p} (v : ∀ i, pRep p (T i) ⟶ Y)

/-- The presheaf of maps into individual members of the family. -/
def atlasPre (T : ι → Aff p) : presheaf p where
  obj X := Σ i, (rep (T i)).obj X
  map f := TypeCat.ofHom fun x ↦ ⟨x.1, (rep (T x.1)).map f x.2⟩
  map_id X := by
    apply ConcreteCategory.hom_ext
    rintro ⟨i, x⟩
    exact congrArg (fun z : (rep (T i)).obj X ↦ (⟨i, z⟩ : Σ j, (rep (T j)).obj X))
      (ConcreteCategory.congr_hom ((rep (T i)).map_id X) x)
  map_comp := by
    intro X Y Z f g
    apply ConcreteCategory.hom_ext
    rintro ⟨i, x⟩
    exact congrArg (fun z : (rep (T i)).obj Z ↦ (⟨i, z⟩ : Σ j, (rep (T j)).obj Z))
      (ConcreteCategory.congr_hom ((rep (T i)).map_comp f g) x)

def atlasMap : atlasPre T ⟶ Y.obj where
  app X := TypeCat.ofHom fun x ↦ value (pMap p x.2.down ≫ v x.1)
  naturality X Z f := by
    apply ConcreteCategory.hom_ext
    rintro ⟨i, ⟨x⟩⟩
    change value (pMap p (f.unop ≫ x) ≫ v i) = Y.obj.map f (value (pMap p x ≫ v i))
    unfold pMap
    rw [← section_comp, Category.assoc, value_comp]
    rfl

def enter (i : ι) : rep (T i) ⟶ atlasPre T where
  app _ := TypeCat.ofHom fun x ↦ ⟨i, x⟩
  naturality _ _ _ := rfl

theorem locally_surjective [EffectiveEpiFamily (fun i ↦ pRep p (T i)) v] :
    Presheaf.IsLocallySurjective (proTopology p) (atlasMap v) := by
  let J := proTopology p
  let adj := sheafificationAdjunction J (Type 1)
  let q := (adj.homEquiv (atlasPre T) Y).symm (atlasMap v)
  have hq : toSheafify J _ ≫ q.hom = atlasMap v :=
    (adj.homEquiv (atlasPre T) Y).apply_symm_apply _
  have he (i : ι) : (sheaf J).map (enter (T := T) i) ≫ q = v i := by
    apply (adj.homEquiv _ _).injective
    rw [adj.homEquiv_naturality_left]
    change enter i ≫ toSheafify J _ ≫ q.hom = _
    rw [hq]
    apply uliftYonedaEquiv.injective
    change value (pMap p (𝟙 (T i)) ≫ v i) = value (v i)
    unfold pMap
    rw [section_id, Category.id_comp]
  have : Epi q := by
    constructor
    intro W f g hfg
    apply EffectiveEpiFamily.hom_ext _ v
    intro i
    rw [← he i, Category.assoc, Category.assoc, hfg]
  have : Sheaf.IsLocallySurjective q := (Sheaf.isLocallySurjective_iff_epi q).mpr inferInstance
  rw [← hq]
  infer_instance

theorem finite_lifts [EffectiveEpiFamily (fun i ↦ pRep p (T i)) v]
    (X : Aff p) (a : pRep p X ⟶ Y) :
    ∃ (J : Type) (_ : Finite J) (Z : J → Aff p) (q : ∀ j, Z j ⟶ X),
      (∀ j, ∃ i, ∃ t : Z j ⟶ T i, pMap p (q j) ≫ a = pMap p t ≫ v i) ∧
      ∀ x, ∃ j, x ∈ range (ptMap (q j)) := by
  have := locally_surjective v
  obtain ⟨J, hJ, Z, q, hq, hc⟩ := pro_refine _
    (Presheaf.imageSieve_mem (proTopology p) (atlasMap v) (U := op X) (value a))
  refine ⟨J, hJ, Z, q, ?_, hc⟩
  intro j
  obtain ⟨⟨i, ⟨t⟩⟩, ht⟩ := hq j
  refine ⟨i, t, value.injective ?_⟩
  rw [value_comp]
  exact ht.symm

end ScottishSixteen.Support.Perf.Etale
end
