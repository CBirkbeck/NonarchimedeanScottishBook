module

public import LocalPerfectoid.Questions.Q16.ProbeIdeal
public import LocalPerfectoid.Questions.Q16.RelationCover

/-! # A uniform support bound from an atlas

Choose finitely many relation charts over the nonprincipal remainder.
On every larger compact probe where the maps agree, the part missed
by these charts has compact image consisting of isolated points.
-/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Support.Perf

open TauCeti CategoryTheory ScottishSixteen.ProfiniteChart Site Set

variable (p : ℕ) [Fact p.Prime] (F : Type) [NontriviallyNormedField F]
    [IsUltrametricDist F] [CompleteSpace F] [CharP F p] [TauCeti.Perfectoid.IsPerfectoidField p F]
    {Y : Sheaf (vTopology p) (Type 1)} {A B X : Aff p}

abbrev onPoints {p : ℕ} [Fact p.Prime] {U V : Aff p} (f : U ⟶ V) :
    U.space.obj → V.space.obj := ptMap f

variable (a b : vRep p (profinite p F K) ⟶ Y)
    (hI : SupportIdeal (agrees p F a b)) (q : X ⟶ profinite p F K)
    {v : vRep p A ⟶ Y} {w : vRep p B ⟶ Y}
    (r : X ⟶ A) (s : X ⟶ B)
    (hr : vMap p q ≫ a = vMap p r ≫ v) (hs : vMap p q ≫ b = vMap p s ≫ w)
    (R : RelationCover v w)

include hr hs

theorem relation_open_cover (S : Set ℕ) (hS : S ∈ agrees p F a b) :
    ∃ (Z : Aff p) (u : Z ⟶ X),
      range (ptMap u) = coord p F q ⁻¹' piece S ∧
      (∀ i, IsOpen (onPoints u ⁻¹' relation r s (R.s i) (R.t i))) ∧
      ∀ x : X.space.obj, coord p F q x ∈ piece S → ∃ i, x ∈ relation r s (R.s i) (R.t i) := by
  obtain ⟨Z, u, hu⟩ := closed_cut p F q (piece_closed S)
  have hm (z) : coord p F (u ≫ q) z ∈ piece S := by
    have h : ptMap u z ∈ range (ptMap u) := ⟨z, rfl⟩
    rw [hu] at h
    exact h
  obtain ⟨e, he⟩ := probe_factor p F (u ≫ q) hm
  have h : vMap p (u ≫ r) ≫ v = vMap p (u ≫ s) ≫ w := by
    change vMap p (inc p F S) ≫ a = vMap p (inc p F S) ≫ b at hS
    unfold vMap at hr hs hS ⊢
    rw [← section_comp, ← section_comp, Category.assoc, Category.assoc, ← hr, ← hs,
      section_comp_assoc, section_comp_assoc, ← he, ← section_comp, Category.assoc, Category.assoc,
      hS]
  refine ⟨Z, u, hu, ?_, ?_⟩
  · intro i
    have eq : onPoints u ⁻¹' relation r s (R.s i) (R.t i) =
        relation (u ≫ r) (u ≫ s) (R.s i) (R.t i) :=
      Set.ext fun z ↦ (relation_base_change u r s _ _ z).symm
    rw [eq]
    exact R.opens _ _ h i
  · intro x hx
    obtain ⟨z, rfl⟩ := (show x ∈ range (ptMap u) by rw [hu]; exact hx)
    obtain ⟨i, hi⟩ := R.covers _ _ h z
    exact ⟨i, (relation_base_change u r s _ _ z).mp hi⟩

include hI

theorem relation_mem (i : R.ι) :
    (pt ⁻¹' (coord p F q '' relation r s (R.s i) (R.t i))) ∈ agrees p F a b := by
  obtain ⟨W, u, j, h₁, h₂, h₃⟩ := full_chart r s (R.s i) (R.t i)
  have hm : vMap p (u ≫ q) ≫ a = vMap p (u ≫ q) ≫ b := by
    have he := R.sound i
    unfold vMap at hr hs he ⊢
    rw [← section_comp, Category.assoc, Category.assoc, hr, hs, section_comp_assoc,
      section_comp_assoc,
      h₁, h₂, ← section_comp, ← section_comp, Category.assoc, Category.assoc, he]
  rw [h₃, ← range_comp]
  exact principal_mem p F a b (hI.fin finite_empty) (u ≫ q) hm

include R in
theorem relation_bound :
    ∃ T ∈ agrees p F a b, ∀ S ∈ agrees p F a b,
      ((S ∩ principalImage p F q) \ T).Finite := by
  let D (i : R.ι) := relation r s (R.s i) (R.t i)
  obtain ⟨Z, u, hu, ho, hc⟩ := relation_open_cover p F a b q r s hr hs R ∅ (hI.fin finite_empty)
  have : CompactSpace Z.space.obj := (affPoints Z).symm.compactSpace
  obtain ⟨d, hd⟩ := isCompact_univ.elim_finite_subcover
    (fun i ↦ onPoints u ⁻¹' D i) ho (by
      intro z _
      have hz : ptMap u z ∈ range (ptMap u) := ⟨z, rfl⟩
      rw [hu] at hz
      exact mem_iUnion.mpr (hc _ hz))
  let M : Set X.space.obj := ⋃ i : d, D i
  have hM (x : X.space.obj) (hx : coord p F q x ∈ piece ∅) : x ∈ M := by
    obtain ⟨z, rfl⟩ := (show x ∈ range (ptMap u) by rw [hu]; exact hx)
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hd (mem_univ z))
    obtain ⟨hid, hi⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨⟨i, hid⟩, hi⟩
  let T := ⋃ i : d, pt ⁻¹' (coord p F q '' D i)
  refine ⟨T, Site.union_mem hI _ (fun i ↦ relation_mem p F a b hI q r s hr hs R i), ?_⟩
  intro S hS
  obtain ⟨W, f, hf, hw, _⟩ := relation_open_cover p F a b q r s hr hs R S hS
  have : CompactSpace W.space.obj := (affPoints W).symm.compactSpace
  have hopen : IsOpen (onPoints f ⁻¹' M) := by
    rw [show M = ⋃ i : d, D i from rfl, preimage_iUnion]
    exact isOpen_iUnion (fun i ↦ hw i)
  let H := (coord p F q ∘ onPoints f) '' (onPoints f ⁻¹' M)ᶜ
  have ht : Continuous (coord p F q ∘ onPoints f) := (points F p K).symm.continuous.comp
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

end ScottishSixteen.Support.Perf
end
