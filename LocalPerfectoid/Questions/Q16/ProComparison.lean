module

public import LocalPerfectoid.Questions.Q16.ProSource

/-! # Open relation loci over pro-étale charts -/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Support.Perf.Etale

open TauCeti CategoryTheory Limits Site Set Opposite
open TauCeti.PreAdicSpace.IsOpenImmersion TopologicalSpace

variable {p : ℕ} [Fact p.Prime] {A B X : Aff p} {Y : Sheaf (proTopology p) (Type 1)}
    {v : pRep p A ⟶ Y} {w : pRep p B ⟶ Y}

theorem Kernel.loci (H : Kernel v w) :
    ∃ (ι : Type) (T : ι → Aff p) (f : ∀ i, T i ⟶ A) (g : ∀ i, T i ⟶ B),
      (∀ i, pMap p (f i) ≫ v = pMap p (g i) ≫ w) ∧
      ∀ (X : Aff p) (a : X ⟶ A) (b : X ⟶ B), pMap p a ≫ v = pMap p b ≫ w →
        (∀ i, IsOpen (relation a b (f i) (g i))) ∧
        ∀ x, ∃ i, x ∈ relation a b (f i) (g i) := by
  obtain ⟨R, s, t, hs, _, sound, unique⟩ := H
  have hR (z : R.obj) : ∃ (T : Aff p) (j : T.space ⟶ R),
      PreAdicSpace.IsOpenImmersion j.hom ∧ z ∈ range j.hom.base := by
    obtain ⟨T, _, j, _, _, hj, hz, _⟩ := hs z
    exact ⟨T, j, hj, hz⟩
  choose T j ho hj using hR
  let f (i) : T i ⟶ A := show (T i).space ⟶ A.space from j i ≫ s
  let g (i) : T i ⟶ B := show (T i).space ⟶ B.space from j i ≫ t
  have he (X : Aff p) (a : X ⟶ A) (b : X ⟶ B) (h : pMap p a ≫ v = pMap p b ≫ w) :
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
      have h₃ : pMap p (u ≫ a) ≫ v = pMap p (u ≫ b) ≫ w := by
        unfold pMap at *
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
  refine ⟨R.obj, T, f, g, fun i ↦ sound _ _, ?_⟩
  intro X a b h
  obtain ⟨q, hq⟩ := he X a b h
  constructor
  · intro i
    rw [hq]
    exact (j i).hom.isOpenEmbedding.isOpen_range.preimage q.hom.base.hom.continuous
  · intro x
    exact ⟨q.hom.base x, by rw [hq]; exact hj _⟩

variable (p) (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F]
    [CompleteSpace F] [CharP F p] [TauCeti.Perfectoid.IsPerfectoidField p F]
    (a b : pRep p (profinite p F K) ⟶ Y)

def TestsIdeal (I : Sys) : Prop :=
  ∀ (W : Aff p) (f : W ⟶ profinite p F K),
    pMap p f ≫ a = pMap p f ≫ b → principalImage p F f ∈ I

abbrev agree := agreement (c (J := proTopology p) p F) a b

theorem TestsIdeal.bound {I : Sys} (hi : TestsIdeal p F a b I) (hI : SupportIdeal I)
    (h₀ : ∅ ∈ agree p F a b) (q : X ⟶ profinite p F K)
    (r : X ⟶ A) (s : X ⟶ B)
    (hr : pMap p q ≫ a = pMap p r ≫ v) (hs : pMap p q ≫ b = pMap p s ≫ w)
    (R : Kernel v w) :
    ∃ T ∈ I, ∀ S ∈ agree p F a b, ((S ∩ principalImage p F q) \ T).Finite := by
  obtain ⟨κ, T, f, g, hfg, hl⟩ := R.loci
  let D (i : κ) := relation r s (f i) (g i)
  have hm (i : κ) : (pt ⁻¹' (coord p F q '' D i)) ∈ I := by
    obtain ⟨W, u, j, h₁, h₂, h₃⟩ := full_chart r s (f i) (g i)
    have he : pMap p (u ≫ q) ≫ a = pMap p (u ≫ q) ≫ b := by
      have h := hfg i
      unfold pMap at hr hs h ⊢
      rw [← section_comp, Category.assoc, Category.assoc, hr, hs, section_comp_assoc,
        section_comp_assoc,
        h₁, h₂, ← section_comp, ← section_comp, Category.assoc, Category.assoc, h]
    unfold D
    rw [h₃, ← range_comp]
    exact hi W (u ≫ q) he
  have hc (S : Set ℕ) (hS : S ∈ agree p F a b) :
      ∃ (Z : Aff p) (u : Z ⟶ X),
        range (ptMap u) = coord p F q ⁻¹' piece S ∧
        (∀ i, IsOpen (onPoints u ⁻¹' D i)) ∧
        ∀ x : X.space.obj, coord p F q x ∈ piece S → ∃ i, x ∈ D i := by
    obtain ⟨Z, u, hu⟩ := closed_cut p F q (piece_closed S)
    have hm (z) : coord p F (u ≫ q) z ∈ piece S := by
      have h : ptMap u z ∈ range (ptMap u) := ⟨z, rfl⟩
      rw [hu] at h
      exact h
    obtain ⟨e, he⟩ := probe_factor p F (u ≫ q) hm
    have h : pMap p (u ≫ r) ≫ v = pMap p (u ≫ s) ≫ w := by
      change pMap p (inc p F S) ≫ a = pMap p (inc p F S) ≫ b at hS
      unfold pMap at hr hs hS ⊢
      rw [← section_comp, ← section_comp, Category.assoc, Category.assoc, ← hr, ← hs,
        section_comp_assoc, section_comp_assoc, ← he, ← section_comp, Category.assoc,
        Category.assoc, hS]
    obtain ⟨ho, hcov⟩ := hl Z _ _ h
    refine ⟨Z, u, hu, ?_, ?_⟩
    · intro i
      have eq : onPoints u ⁻¹' relation r s (f i) (g i) =
          relation (u ≫ r) (u ≫ s) (f i) (g i) :=
        Set.ext fun z ↦ (relation_base_change u r s _ _ z).symm
      unfold D
      rw [eq]
      exact ho i
    · intro x hx
      obtain ⟨z, rfl⟩ := (show x ∈ range (ptMap u) by rw [hu]; exact hx)
      obtain ⟨i, hi⟩ := hcov z
      exact ⟨i, (relation_base_change u r s _ _ z).mp hi⟩

  obtain ⟨Z, u, hu, ho, hc₀⟩ := hc ∅ h₀
  have : CompactSpace Z.space.obj := (affPoints Z).symm.compactSpace
  obtain ⟨d, hd⟩ := isCompact_univ.elim_finite_subcover
    (fun i ↦ onPoints u ⁻¹' D i) ho (by
      intro z _
      have hz : ptMap u z ∈ range (ptMap u) := ⟨z, rfl⟩
      rw [hu] at hz
      exact mem_iUnion.mpr (hc₀ _ hz))
  let M : Set X.space.obj := ⋃ i : d, D i
  have hM (x : X.space.obj) (hx : coord p F q x ∈ piece ∅) : x ∈ M := by
    obtain ⟨z, rfl⟩ := (show x ∈ range (ptMap u) by rw [hu]; exact hx)
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hd (mem_univ z))
    obtain ⟨hid, hi⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨⟨i, hid⟩, hi⟩
  let T := ⋃ i : d, pt ⁻¹' (coord p F q '' D i)
  refine ⟨T, Site.union_mem hI _ (fun i ↦ hm i), ?_⟩
  intro S hS
  obtain ⟨W, f, hf, hw, _⟩ := hc S hS
  have : CompactSpace W.space.obj := (affPoints W).symm.compactSpace
  have hopen : IsOpen (onPoints f ⁻¹' M) := by
    rw [show M = ⋃ i : d, D i from rfl, preimage_iUnion]
    exact isOpen_iUnion (fun i ↦ hw i)
  let H := (coord p F q ∘ onPoints f) '' (onPoints f ⁻¹' M)ᶜ
  have ht : Continuous (coord p F q ∘ onPoints f) :=
    (ProfiniteChart.points F p K).symm.continuous.comp
    ((Perf.forget p).map (f ≫ q)).hom.base.hom.continuous
  have hd : IsDiscrete H := by
    apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
    rintro _ ⟨x, hx, rfl⟩
    have hn : ∃ n, pt n = coord p F q (onPoints f x) := by
      by_contra h
      exact hx (hM _ fun n hn ↦ (h ⟨n, hn⟩).elim)
    obtain ⟨n, hn⟩ := hn
    exact ⟨{coord p F q (onPoints f x)}, hn ▸ pt_open n,
      inter_eq_left.mpr (singleton_subset_iff.mpr ⟨x, hx, rfl⟩)⟩
  apply (((hopen.isClosed_compl.isCompact.image ht).finite hd).preimage pt_injective.injOn).subset
  rintro n ⟨⟨hn, x, hx⟩, hT⟩
  have hm : coord p F q x ∈ piece S := hx.symm ▸ pt_piece.mpr hn
  obtain ⟨z, rfl⟩ := (show x ∈ range (ptMap f) by rw [hf]; exact hm)
  refine ⟨z, ?_, hx⟩
  intro hz
  obtain ⟨i, hi⟩ := mem_iUnion.mp (show onPoints f z ∈ M from hz)
  exact hT (mem_iUnion.mpr ⟨i, _, hi, hx⟩)

end ScottishSixteen.Support.Perf.Etale
end
