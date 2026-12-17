module

public import LocalPerfectoid.Questions.Q16.Extend

/-! # Extension of agreement through the double orthogonal -/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Support.Perf.Etale

open TauCeti CategoryTheory Limits Site Set Opposite
open TauCeti.PreAdicSpace.IsOpenImmersion TopologicalSpace

variable {p : ℕ} [Fact p.Prime] {A B X : Aff p} {Y : Sheaf (proTopology p) (Type 1)}
    {v : pRep p A ⟶ Y} {w : pRep p B ⟶ Y}

theorem Kernel.charts (H : Kernel v w) :
    ∃ (ι : Type) (T : ι → Aff p) (f : ∀ i, T i ⟶ A) (g : ∀ i, T i ⟶ B),
      (∀ i, pMap p (f i) ≫ v = pMap p (g i) ≫ w) ∧
      (∀ i, ∀ (W : Aff p) (u v : W ⟶ T i), u ≫ f i = v ≫ f i →
        u ≫ g i = v ≫ g i → u = v) ∧
      ∀ (X : Aff p) (a : X ⟶ A) (b : X ⟶ B), pMap p a ≫ v = pMap p b ≫ w →
        (∀ i, IsOpen (relation a b (f i) (g i))) ∧
        (∀ x, ∃ i, x ∈ relation a b (f i) (g i)) ∧
        ∀ i, (∀ x, x ∈ relation a b (f i) (g i)) →
          ∃ u : X ⟶ T i, u ≫ f i = a ∧ u ≫ g i = b := by
  obtain ⟨R, s, t, hs, _, sound, unique⟩ := H
  have hR (z : R.obj) : ∃ (T : Aff p) (j : T.space ⟶ R),
      PreAdicSpace.IsOpenImmersion j.hom ∧ z ∈ range j.hom.base := by
    obtain ⟨T, _, j, _, _, hj, hz, _⟩ := hs z
    exact ⟨T, j, hj, hz⟩
  choose T j ho hj using hR
  let f (i) : T i ⟶ A := show (T i).space ⟶ A.space from j i ≫ s
  let g (i) : T i ⟶ B := show (T i).space ⟶ B.space from j i ≫ t
  have he (X : Aff p) (a : X ⟶ A) (b : X ⟶ B) (h : pMap p a ≫ v = pMap p b ≫ w) :
      ∃ q : X.space ⟶ R, (q ≫ s = (Perf.forget p).map a ∧ q ≫ t = (Perf.forget p).map b) ∧
          ∀ i, relation a b (f i) (g i) = q.hom.base ⁻¹' Set.range (j i).hom.base := by
    obtain ⟨q, ⟨h₁, h₂⟩, _⟩ := unique X a b h
    refine ⟨q, ⟨h₁, h₂⟩, ?_⟩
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
  refine ⟨R.obj, T, f, g, fun i ↦ sound _ _, ?_, ?_⟩
  · intro i W u v h₁ h₂
    let U := (Perf.forget p).map u
    let V := (Perf.forget p).map v
    have h := sound W (U ≫ j i)
    have hj : U ≫ j i = V ≫ j i := by
      apply (unique W _ _ h).unique
      · exact ⟨by erw [Category.assoc]; rfl, by erw [Category.assoc]; rfl⟩
      · exact ⟨by erw [Category.assoc]; exact congrArg (Perf.forget p).map h₁.symm,
          by erw [Category.assoc]; exact congrArg (Perf.forget p).map h₂.symm⟩
    exact (cancel_mono (j i)).mp hj
  intro X a b h
  obtain ⟨q, ⟨h₁, h₂⟩, hq⟩ := he X a b h
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rw [hq]
    exact (j i).hom.isOpenEmbedding.isOpen_range.preimage q.hom.base.hom.continuous
  · intro x
    exact ⟨q.hom.base x, by rw [hq]; exact hj _⟩
  · intro i hi
    have hh : range q.hom.base ⊆ range (j i).hom.base := by
      rintro _ ⟨x, rfl⟩
      have h := hi x
      rw [hq] at h
      exact h
    let k : X.space ⟶ (T i).space := ObjectProperty.homMk (lift _ _ hh)
    have hk : k ≫ j i = q := ObjectProperty.hom_ext _ (lift_fac _ _ hh)
    refine ⟨k, ?_, ?_⟩
    · change k ≫ j i ≫ s = (Perf.forget p).map a
      rw [← Category.assoc, hk, h₁]
    · change k ≫ j i ≫ t = (Perf.forget p).map b
      rw [← Category.assoc, hk, h₂]

variable (p) (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F]
    [CharP F p] [TauCeti.Perfectoid.IsPerfectoidField p F]
    {I : Sys} {T : Set ℕ}

/-- Openness over a saturated support can be checked on the original pieces. -/
theorem open_on_pieces (q : X ⟶ profinite p F K) (hI : SupportIdeal I)
    (hT : T ∈ orth (orth I)) (hq : ∀ x, coord p F q x ∈ piece T)
    (D : Set X.space.obj)
    (ho : ∀ S ∈ I, ∀ (W : Aff p) (u : W ⟶ X), (∀ y, coord p F (u ≫ q) y ∈ piece S) →
      IsOpen (onPoints u ⁻¹' D)) : IsOpen D := by
  let Q : X.space.obj → K := coord p F q
  have hc : Continuous Q :=
    (ProfiniteChart.points F p K).symm.continuous.comp
    ((Perf.forget p).map q).hom.base.hom.continuous
  have loc (S : Set ℕ) (hS : S ∈ I) :
      ∃ U : Set X.space.obj, IsOpen U ∧ ∀ x, Q x ∈ piece S → (x ∈ U ↔ x ∈ D) := by
    obtain ⟨W, u, hu, _, he⟩ := closed_slice p F q (piece_closed S)
    have h (y) : coord p F (u ≫ q) y ∈ piece S := by
      have h : ptMap u y ∈ range (ptMap u) := ⟨y, rfl⟩
      rw [hu] at h
      exact h
    obtain ⟨U, hU, heq⟩ := he.isInducing.isOpen_iff.mp (ho S hS W u h)
    refine ⟨U, hU, ?_⟩
    intro x hx
    obtain ⟨y, rfl⟩ := (show x ∈ range (ptMap u) by rw [hu]; exact hx)
    exact Set.ext_iff.mp heq y
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  by_cases h : ∃ n, pt n = Q x
  · obtain ⟨n, hn⟩ := h
    obtain ⟨U, hU, hD⟩ := loc {n} (hI.fin (finite_singleton _))
    refine ⟨U ∩ Q ⁻¹' {pt n}, ?_, hU.inter ((pt_open n).preimage hc),
      (hD x (by rw [← hn]; exact pt_piece.mpr rfl)).mpr hx, hn.symm⟩
    rintro y ⟨hy, hq⟩
    exact (hD y (by rw [show Q y = pt n from hq]; exact pt_piece.mpr rfl)).mp hy
  obtain ⟨U, hU, hD⟩ := loc ∅ (hI.fin finite_empty)
  have hx' : x ∈ U := (hD x fun n hn ↦ (h ⟨n, hn⟩).elim).mpr hx
  obtain ⟨Y, u, ho', hx'', hs⟩ := rational_neighbourhood X ⟨U, hU⟩ x hx'
  let V := range (onPoints u)
  have : CompactSpace Y.space.obj := (affPoints Y).symm.compactSpace
  have hu : Continuous (onPoints u) := ((Perf.forget p).map u).hom.base.hom.continuous
  have hv : IsCompact V := isCompact_range hu
  let E := pt ⁻¹' (Q '' (V \ D))
  have hb : E ∈ orth I := by
    intro S hS
    obtain ⟨N, hN, hND⟩ := loc S hS
    have hfin := finite_off_remainder _ hc ((V ∩ Q ⁻¹' piece S) \ N)
      ((hv.inter_right ((piece_closed S).preimage hc)).diff hN) (by
        rintro z ⟨⟨hz, hz'⟩, hn⟩ hr
        exact hn ((hND z hz').mpr ((hD z hr).mp (hs hz))))
    apply hfin.subset
    rintro n ⟨hn, z, ⟨hz, hd⟩, hzn⟩
    have hz' : Q z ∈ piece S := by rw [hzn]; exact pt_piece.mpr hn
    exact ⟨z, ⟨⟨hz, hz'⟩, fun hn ↦ hd ((hND z hz').mp hn)⟩, hzn⟩
  have hf : E.Finite := (hT hb).subset (by
    intro n hn
    refine ⟨hn, ?_⟩
    obtain ⟨z, _, hz⟩ := hn
    exact hq z n hz.symm)
  refine ⟨V ∩ Q ⁻¹' (pt '' E)ᶜ, ?_, ho'.inter ((hf.image pt).isClosed.isOpen_compl.preimage hc),
    hx'', fun ⟨n, _, hn⟩ ↦ h ⟨n, hn⟩⟩
  rintro z ⟨hz, hz'⟩
  by_contra hd
  have hr : Q z ∉ piece ∅ := fun he ↦ hd ((hD z he).mp (hs hz))
  have he : ∃ n, pt n = Q z := by
    by_contra he
    exact hr (fun n hn ↦ (he ⟨n, hn⟩).elim)
  obtain ⟨n, hn⟩ := he
  exact hz' ⟨n, ⟨z, ⟨hz, hd⟩, hn.symm⟩, hn⟩

theorem kernel_saturation (H : Kernel v w) (hI : SupportIdeal I)
    (hT : T ∈ orth (orth I)) (q : X ⟶ profinite p F K) (hq : ∀ x, coord p F q x ∈ piece T)
    (r : X ⟶ A) (s : X ⟶ B)
    (h : ∀ S ∈ I, ∀ (W : Aff p) (u : W ⟶ X), (∀ y, coord p F (u ≫ q) y ∈ piece S) →
      pMap p (u ≫ r) ≫ v = pMap p (u ≫ s) ≫ w) :
    pMap p r ≫ v = pMap p s ≫ w := by
  obtain ⟨ι, Z, f, g, hfg, hm, hl⟩ := H.charts
  let D i := relation r s (f i) (g i)
  have ho (i) : IsOpen (D i) := by
    apply open_on_pieces p F q hI hT hq
    intro S hS W u hu
    have he : onPoints u ⁻¹' D i = relation (u ≫ r) (u ≫ s) (f i) (g i) :=
      Set.ext fun z ↦ (relation_base_change u r s _ _ z).symm
    rw [he]
    exact (hl W _ _ (h S hS W u hu)).1 i
  have hcov (x : X.space.obj) : ∃ i, x ∈ D i := by
    obtain ⟨S, hS, hx⟩ : ∃ S ∈ I, coord p F q x ∈ piece S := by
      by_cases he : ∃ n, pt n = coord p F q x
      · obtain ⟨n, hn⟩ := he
        exact ⟨{n}, hI.fin (finite_singleton _), by rw [← hn]; exact pt_piece.mpr rfl⟩
      · exact ⟨∅, hI.fin finite_empty, fun n hn ↦ (he ⟨n, hn⟩).elim⟩
    obtain ⟨W, u, hu⟩ := closed_cut p F q (piece_closed S)
    have ht (y) : coord p F (u ≫ q) y ∈ piece S := by
      have h : ptMap u y ∈ range (ptMap u) := ⟨y, rfl⟩
      rw [hu] at h
      exact h
    obtain ⟨y, rfl⟩ := (show x ∈ range (ptMap u) by rw [hu]; exact hx)
    obtain ⟨i, hi⟩ := (hl W _ _ (h S hS W u ht)).2.1 y
    exact ⟨i, (relation_base_change u r s _ _ y).mp hi⟩
  let L : Sieve X := {
    arrows := fun W u ↦ pMap p (u ≫ r) ≫ v = pMap p (u ≫ s) ≫ w
    downward_closed := by
      intro W U u h z
      unfold pMap at h ⊢
      rw [Category.assoc, Category.assoc, ← section_comp_assoc _ z (u ≫ r),
        ← section_comp_assoc _ z (u ≫ s), h] }
  have hL : L ∈ proTopology p X := by
    apply pro_local_cover
    intro x
    obtain ⟨i, hi⟩ := hcov x
    refine ⟨⟨D i, ho i⟩, hi, ?_⟩
    intro W u hu
    have lifts (S) (hS : S ∈ I) (M : Aff p) (k : M ⟶ W)
        (hk : ∀ y, coord p F (k ≫ u ≫ q) y ∈ piece S) :
        ∃ e : M ⟶ Z i, e ≫ f i = k ≫ u ≫ r ∧ e ≫ g i = k ≫ u ≫ s := by
      have hh := h S hS M (k ≫ u) (by rw [Category.assoc]; exact hk)
      rw [Category.assoc, Category.assoc] at hh
      apply (hl M _ _ hh).2.2 i
      intro z
      apply (relation_base_change k _ _ _ _ z).mpr
      apply (relation_base_change u _ _ _ _ _).mpr
      exact hu ⟨ptMap k z, rfl⟩
    obtain ⟨e, he, he'⟩ := extend_pair p F (u ≫ q) hI hT (fun y ↦ hq (ptMap u y))
      (u ≫ r) (u ≫ s) (f i) (g i) (hm i) lifts
    change pMap p (u ≫ r) ≫ v = pMap p (u ≫ s) ≫ w
    have hfg' := hfg i
    unfold pMap at hfg' ⊢
    rw [← he, ← he', ← section_comp, ← section_comp, Category.assoc, Category.assoc, hfg']
  apply value.injective
  apply (Y.property.isSheafFor L hL).isSeparatedFor.ext
  intro W u hu
  rw [← value_comp, ← value_comp]
  apply congrArg value
  rw [section_comp_assoc, section_comp_assoc]
  exact hu

theorem saturated (hY : Diamond Y) (a b : pRep p (profinite p F K) ⟶ Y)
    (hI : SupportIdeal I) (hi : I ⊆ agree p F a b) :
    orth (orth I) ⊆ agree p F a b := by
  obtain ⟨ι, Z, v, hc, hk⟩ := hY
  have := locally_surjective v
  intro T hT
  let x := pMap p (inc p F T) ≫ a
  let y := pMap p (inc p F T) ≫ b
  have h := (proTopology p).intersection_covering
    (Presheaf.imageSieve_mem (proTopology p) (atlasMap v) (U := op _) (value x))
    (Presheaf.imageSieve_mem (proTopology p) (atlasMap v) (U := op _) (value y))
  change x = y
  apply value.injective
  apply (Y.property.isSheafFor _ h).isSeparatedFor.ext
  rintro W f ⟨⟨⟨i, ⟨u⟩⟩, hu⟩, ⟨⟨j, ⟨w⟩⟩, hw⟩⟩
  rw [← value_comp, ← value_comp]
  have hu' : pMap p (f ≫ inc p F T) ≫ a = pMap p u ≫ v i := by
    unfold pMap
    rw [← section_comp_assoc]
    apply value.injective
    rw [value_comp]
    exact hu.symm
  have hw' : pMap p (f ≫ inc p F T) ≫ b = pMap p w ≫ v j := by
    unfold pMap
    rw [← section_comp_assoc]
    apply value.injective
    rw [value_comp]
    exact hw.symm
  apply congrArg value
  unfold x y pMap
  rw [section_comp_assoc, section_comp_assoc, hu', hw']
  apply kernel_saturation p F (hk i j) hI hT (f ≫ inc p F T)
    (fun z ↦ coord_probe p F T (ptMap f z))
  intro S hS V g hg
  obtain ⟨e, he⟩ := probe_factor p F (g ≫ f ≫ inc p F T) hg
  have h' : pMap p (inc p F S) ≫ a = pMap p (inc p F S) ≫ b := hi hS
  unfold pMap at hu' hw' h' ⊢
  rw [← section_comp, ← section_comp, Category.assoc, Category.assoc, ← hu', ← hw',
    section_comp_assoc, section_comp_assoc, ← he, ← section_comp, Category.assoc, Category.assoc,
    h']

end ScottishSixteen.Support.Perf.Etale
end
