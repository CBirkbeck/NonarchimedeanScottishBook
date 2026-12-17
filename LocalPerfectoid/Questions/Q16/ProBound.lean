module

public import LocalPerfectoid.Questions.Q16.ProComparison

/-! # A finite-exception bound for arbitrary pro-étale diamond targets -/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Support.Perf.Etale

open TauCeti CategoryTheory Limits Site Set Opposite ScottishSixteen.ProfiniteChart

variable {p : ℕ} [Fact p.Prime] {Y : Sheaf (proTopology p) (Type 1)}
    {ι : Type} {T : ι → Aff p} (v : ∀ i, pRep p (T i) ⟶ Y)

theorem lift_pair [EffectiveEpiFamily (fun i ↦ pRep p (T i)) v]
    (X : Aff p) (a b : pRep p X ⟶ Y) :
    ∃ (J : Type) (_ : Finite J) (Z : J → Aff p) (q : ∀ j, Z j ⟶ X),
      (∀ j, ∃ i k, ∃ (u : Z j ⟶ T i) (w : Z j ⟶ T k),
        pMap p (q j) ≫ a = pMap p u ≫ v i ∧ pMap p (q j) ≫ b = pMap p w ≫ v k) ∧
      ∀ x, ∃ j, x ∈ range (ptMap (q j)) := by
  obtain ⟨I, hI, W, f, ha, hf⟩ := finite_lifts v X a
  choose J hJ Z g hb hg using fun i ↦ finite_lifts v (W i) (pMap p (f i) ≫ b)
  refine ⟨Σ i, J i, inferInstance, fun t ↦ Z t.1 t.2, fun t ↦ g t.1 t.2 ≫ f t.1, ?_, ?_⟩
  · rintro ⟨i, j⟩
    obtain ⟨s, u, hu⟩ := ha i
    obtain ⟨t, w, hw⟩ := hb i j
    refine ⟨s, t, g i j ≫ u, w, ?_, ?_⟩
    · unfold pMap at hu ⊢
      rw [← section_comp, Category.assoc, hu, section_comp_assoc]
    · unfold pMap at hw
      rwa [section_comp_assoc] at hw
  · intro x
    obtain ⟨i, y, rfl⟩ := hf x
    obtain ⟨j, z, rfl⟩ := hg i y
    exact ⟨⟨i, j⟩, z, rfl⟩

variable (p) (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F]
    [CompleteSpace F] [CharP F p] [TauCeti.Perfectoid.IsPerfectoidField p F]

theorem dominates (a b : pRep p (profinite p F K) ⟶ Y)
    (hY : Diamond Y) {I : Sys} (hi : TestsIdeal p F a b I) (hI : SupportIdeal I)
    (h₀ : ∅ ∈ agree p F a b) :
    ∃ T ∈ I, ∀ S ∈ agree p F a b, (S \ T).Finite := by
  classical
  obtain ⟨ι, A, v, he, hk⟩ := hY
  obtain ⟨J, hJ, Z, q, hl, hq⟩ := lift_pair v _ a b
  have hloc (i : J) : ∃ T ∈ I, ∀ S ∈ agree p F a b,
      ((S ∩ principalImage p F (q i)) \ T).Finite := by
    obtain ⟨s, t, u, w, hu, hw⟩ := hl i
    exact TestsIdeal.bound p F a b hi hI h₀ (q i) u w hu hw (hk s t)
  choose T hT hfin using hloc
  refine ⟨⋃ i, T i, Site.union_mem hI T hT, ?_⟩
  intro S hS
  apply (Set.finite_iUnion fun i ↦ hfin i S hS).subset
  rintro n ⟨hn, ht⟩
  obtain ⟨i, z, hz⟩ := hq (points F p K (pt n))
  refine mem_iUnion.mpr ⟨i, ⟨hn, ⟨z, ?_⟩⟩, fun h ↦ ht (mem_iUnion.mpr ⟨i, h⟩)⟩
  exact (congrArg (points F p K).symm hz).trans ((points F p K).symm_apply_apply _)

theorem support_orth (I : Sys) : SupportIdeal (orth I) where
  fin := by
    intro A hA S _
    exact hA.inter_of_right _
  lower := by
    intro A B h hs S hu
    exact Set.Finite.subset (hs hu) (fun _ hn ↦ ⟨hn.1, h hn.2⟩)
  union := by
    intro A B hA hB S hs
    change (S ∩ (A ∪ B)).Finite
    rw [inter_union_distrib_left]
    exact Set.Finite.union (hA hs) (hB hs)

end ScottishSixteen.Support.Perf.Etale
end
