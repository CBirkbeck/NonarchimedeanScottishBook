module

public import LocalPerfectoid.Questions.Q16.RelationCompact
public import LocalPerfectoid.Questions.Q16.DoubleSheaf

/-! # Affinoid charts on a relation

Given affine tests mapping to two charts, record the points obtained
from simultaneous lifts to a chart of their relation. This construction
commutes with arbitrary base change on tests. An open affinoid atlas of
a representing perfectoid space supplies an open covering of these loci.
-/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Support.Perf

open TauCeti TauCeti.PreAdicSpace.IsOpenImmersion CategoryTheory TopologicalSpace

variable {p : ℕ} [Fact p.Prime] {A B T X : Aff p}
    {Y : Sheaf (vTopology p) (Type 1)}

def relation (a : X ⟶ A) (b : X ⟶ B) (s : T ⟶ A) (t : T ⟶ B) : Set X.space.obj :=
  {x | ∃ (W : Aff p) (g : W ⟶ X) (k : W ⟶ T), g ≫ a = k ≫ s ∧ g ≫ b = k ≫ t ∧
    x ∈ Set.range (ptMap g)}

theorem full_chart (a : X ⟶ A) (b : X ⟶ B) (s : T ⟶ A) (t : T ⟶ B) :
    ∃ (W : Aff p) (i : W ⟶ X) (j : W ⟶ T), i ≫ a = j ≫ s ∧ i ≫ b = j ≫ t ∧
      relation a b s t = Set.range (ptMap i) := by
  obtain ⟨W, i, j, h₁, h₂, h₃⟩ := simultaneous a b s t
  refine ⟨W, i, j, h₁, h₂, Set.Subset.antisymm ?_ (fun _ hx ↦ ⟨W, i, j, h₁, h₂, hx⟩)⟩
  rintro x ⟨V, f, g, hf, hg, hx⟩
  exact h₃ V f g hf hg hx

theorem relation_base_change {Z : Aff p} (u : Z ⟶ X) (a : X ⟶ A) (b : X ⟶ B)
    (s : T ⟶ A) (t : T ⟶ B) (z : Z.space.obj) :
    z ∈ relation (u ≫ a) (u ≫ b) s t ↔ ptMap u z ∈ relation a b s t := by
  constructor
  · rintro ⟨W, g, k, h₁, h₂, y, rfl⟩
    exact ⟨W, g ≫ u, k, (Category.assoc ..).trans h₁, (Category.assoc ..).trans h₂, y, rfl⟩
  · rintro ⟨W, g, k, h₁, h₂, y, hy⟩
    obtain ⟨V, f, h, sq, hz⟩ := fibre X W Z g u
    obtain ⟨w, _, hw⟩ := hz y z hy
    have e : f ≫ g = h ≫ u := sq.w
    refine ⟨V, h, f ≫ k, ?_, ?_, w, hw⟩
    · rw [← Category.assoc, ← e, Category.assoc, h₁, Category.assoc]
    · rw [← Category.assoc, ← e, Category.assoc, h₂, Category.assoc]

/-- The part of an open atlas for an equivalence relation needed in the proof.
No quasi-compactness condition is imposed on the relation. -/
structure RelationCover (v : vRep p A ⟶ Y) (w : vRep p B ⟶ Y) where
  ι : Type
  chart : ι → Aff p
  s : ∀ i, chart i ⟶ A
  t : ∀ i, chart i ⟶ B
  sound : ∀ i, vMap p (s i) ≫ v = vMap p (t i) ≫ w
  opens : ∀ {Z : Aff p} (a : Z ⟶ A) (b : Z ⟶ B), vMap p a ≫ v = vMap p b ≫ w →
    ∀ i, IsOpen (relation a b (s i) (t i))
  covers : ∀ {Z : Aff p} (a : Z ⟶ A) (b : Z ⟶ B), vMap p a ≫ v = vMap p b ≫ w →
    ∀ z, ∃ i, z ∈ relation a b (s i) (t i)

/-- A perfectoid atlas with representable relation, with no condition on the
projections of the relation. All maps here are maps of adic spaces. -/
def Represented (v : vRep p A ⟶ Y) (w : vRep p B ⟶ Y) : Prop :=
  ∃ (R : AdicSpace.{0}) (s : R ⟶ A.space) (t : R ⟶ B.space),
    (∀ z : R.obj, ∃ (T : Aff p) (j : T.space ⟶ R),
      TauCeti.PreAdicSpace.IsOpenImmersion j.hom ∧ z ∈ Set.range j.hom.base) ∧
    (∀ (X : Aff p) (g : X.space ⟶ R),
      vMap p (X := X) (Y := A) (show X.space ⟶ A.space from g ≫ s) ≫ v =
        vMap p (X := X) (Y := B) (show X.space ⟶ B.space from g ≫ t) ≫ w) ∧
    ∀ (X : Aff p) (a : X ⟶ A) (b : X ⟶ B), vMap p a ≫ v = vMap p b ≫ w →
      ∃! g : X.space ⟶ R, g ≫ s = (Perf.forget p).map a ∧ g ≫ t = (Perf.forget p).map b

theorem Represented.cover {v : vRep p A ⟶ Y} {w : vRep p B ⟶ Y} (H : Represented v w) :
    Nonempty (RelationCover v w) := by
  obtain ⟨R, s, t, hR, sound, unique⟩ := H
  choose T j ho hj using hR
  let f (i) : T i ⟶ A := show (T i).space ⟶ A.space from j i ≫ s
  let g (i) : T i ⟶ B := show (T i).space ⟶ B.space from j i ≫ t
  have he (X : Aff p) (a : X ⟶ A) (b : X ⟶ B) (h : vMap p a ≫ v = vMap p b ≫ w) :
      ∃ q : X.space ⟶ R, ∀ i, relation a b (f i) (g i) = q.hom.base ⁻¹' Set.range
      (j i).hom.base := by
    obtain ⟨q, ⟨h₁, h₂⟩, _⟩ := unique X a b h
    refine ⟨q, ?_⟩
    intro i
    ext x
    constructor
    · rintro ⟨Z, u, k, hf, hg, z, rfl⟩
      let U := (Perf.forget p).map u
      let K := (Perf.forget p).map k
      have h₃ : vMap p (u ≫ a) ≫ v = vMap p (u ≫ b) ≫ w := by
        unfold vMap at *
        rw [← Site.section_comp, ← Site.section_comp, Category.assoc, Category.assoc, h]
      have hq : U ≫ q = K ≫ j i := by
        apply (unique Z _ _ h₃).unique
        · exact ⟨by erw [Category.assoc, h₁]; rfl, by erw [Category.assoc, h₂]; rfl⟩
        · exact ⟨by erw [Category.assoc]; exact congrArg (Perf.forget p).map hf.symm,
            by erw [Category.assoc]; exact congrArg (Perf.forget p).map hg.symm⟩
      exact ⟨K.hom.base z, congrArg (fun e ↦ e.hom.base z) hq.symm⟩
    · intro hx
      let O : Opens X.space.obj := ⟨q.hom.base ⁻¹' Set.range (j i).hom.base,
        (j i).hom.isOpenEmbedding.isOpen_range.preimage q.hom.base.hom.continuous⟩
      obtain ⟨Z, u, _, hz, hu⟩ := rational_neighbourhood X O x hx
      let U := (Perf.forget p).map u
      have hh : Set.range (U ≫ q).hom.base ⊆ Set.range (j i).hom.base := by
        rintro _ ⟨z, rfl⟩
        exact hu ⟨z, rfl⟩
      let K : Z.space ⟶ (T i).space := ObjectProperty.homMk (lift _ _ hh)
      have hk : K ≫ j i = U ≫ q := ObjectProperty.hom_ext _ (lift_fac _ _ hh)
      refine ⟨Z, u, K, ?_, ?_, hz⟩
      · change U ≫ (Perf.forget p).map a = K ≫ j i ≫ s
        erw [← Category.assoc K, hk, Category.assoc, h₁]; rfl
      · change U ≫ (Perf.forget p).map b = K ≫ j i ≫ t
        erw [← Category.assoc K, hk, Category.assoc, h₂]; rfl
  refine ⟨⟨R.obj, T, f, g, fun i ↦ sound _ _, ?_, ?_⟩⟩
  · intro X a b h i
    obtain ⟨q, hq⟩ := he X a b h
    rw [hq]
    exact (j i).hom.isOpenEmbedding.isOpen_range.preimage q.hom.base.hom.continuous
  · intro X a b h x
    obtain ⟨q, hq⟩ := he X a b h
    exact ⟨q.hom.base x, by rw [hq]; exact hj _⟩

end ScottishSixteen.Support.Perf
end
