module

public import LocalPerfectoid.Questions.Q16.Remainder

/-! # A perfectoid representing space for the model relation -/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Support.Perf.Remainder

open TauCeti TauCeti.AdicSpace CategoryTheory Site Set ScottishSixteen.ProfiniteChart
open TopologicalSpace

variable (p : ℕ) [Fact p.Prime] (F : Type) [NontriviallyNormedField F]
    [IsUltrametricDist F] [CompleteSpace F] [CharP F p] [TauCeti.Perfectoid.IsPerfectoidField p F]
    (J : Set ℕ)

def region : Opens (chart F p (Whole J)).obj :=
  ⟨(points F p (Whole J)).symm ⁻¹' block J univ,
    (block_open J _).preimage (points F p _).symm.continuous⟩

abbrev model := (chart F p (Whole J)).restrict (region p F J)
abbrev enter := (chart F p (Whole J)).ofRestrict (region p F J)

def down : model p F J ⟶ chart F p K := enter p F J ≫ ProfiniteChart.map F p (π J)

def basePoint (z : (model p F J).obj) : Whole J :=
  (points F p (Whole J)).symm ((enter p F J).hom.base z)

theorem basePoint_mem (z : (model p F J).obj) : basePoint p F J z ∈ block J univ := by
  unfold basePoint enter
  rw [ofRestrict_base_apply]
  exact z.property

theorem chart_map {A : Set ℕ} (hA : A.Finite) :
    ∃ f : chart F p (piece (Jᶜ ∪ A)) ⟶ chart F p (Whole J),
      PreAdicSpace.IsOpenImmersion f.hom ∧ f ≫ ProfiniteChart.map F p (π J) =
        probe F p (Jᶜ ∪ A) ∧
      ∀ z, z ∈ range f.hom.base ↔ (points F p (Whole J)).symm z ∈ block J A := by
  have : CompactSpace (block J A) :=
    isCompact_iff_compactSpace.mp (block_clopen J hA).isClosed.isCompact
  obtain ⟨e, he⟩ := block_homeo J hA
  let r : C(piece (Jᶜ ∪ A), block J A) := ⟨e.symm, e.symm.continuous⟩
  let t : C(block J A, piece (Jᶜ ∪ A)) := ⟨e, e.continuous⟩
  let m : C(block J A, Whole J) := ⟨Subtype.val, continuous_subtypeVal⟩
  let u := ProfiniteChart.map F p r
  let v := ProfiniteChart.map F p t
  have h₁ : u ≫ v = 𝟙 _ := by
    unfold u v
    rw [← map_comp, show t.comp r = ContinuousMap.id _ from ContinuousMap.ext e.apply_symm_apply,
      map_id]
  have h₂ : v ≫ u = 𝟙 _ := by
    unfold u v
    rw [← map_comp, show r.comp t = ContinuousMap.id _ from ContinuousMap.ext e.symm_apply_apply,
      map_id]
  have : IsIso u.hom := ⟨⟨v.hom, congrArg (fun g ↦ g.hom) h₁, congrArg (fun g ↦ g.hom) h₂⟩⟩
  have : PreAdicSpace.IsOpenImmersion (ProfiniteChart.map F p m).hom :=
    open_immersion_of_clopen F p (block_clopen J hA)
  refine ⟨u ≫ ProfiniteChart.map F p m, PreAdicSpace.IsOpenImmersion.comp _ _, ?_, ?_⟩
  · have hπ : (π J).comp (m.comp r) = ⟨Subtype.val, continuous_subtypeVal⟩ :=
      ContinuousMap.ext fun z ↦ (he (e.symm z)).symm.trans (congrArg Subtype.val
        (e.apply_symm_apply z))
    unfold u
    rw [← map_comp, ← map_comp, hπ]
    rfl
  · intro z
    unfold u
    rw [← map_comp]
    constructor
    · rintro ⟨w, rfl⟩
      obtain ⟨x, rfl⟩ := (points F p (piece (Jᶜ ∪ A))).surjective w
      rw [map_points, Homeomorph.symm_apply_apply]
      exact (e.symm x).property
    · intro hz
      let b : block J A := ⟨_, hz⟩
      refine ⟨points F p _ (e b), ?_⟩
      rw [map_points]
      change points F p _ (e.symm (e b)).val = z
      rw [e.symm_apply_apply]
      exact (points F p _).apply_symm_apply _

theorem chart_lift {A : Set ℕ} (hA : A.Finite) :
    ∃ i : chart F p (piece (Jᶜ ∪ A)) ⟶ model p F J,
      PreAdicSpace.IsOpenImmersion i.hom ∧ i ≫ down p F J = probe F p (Jᶜ ∪ A) ∧
      ∀ z, basePoint p F J z ∈ block J A → z ∈ range i.hom.base := by
  obtain ⟨f, ho, hf, hr⟩ := chart_map p F J hA
  have h : range f.hom.base ⊆ range (enter p F J).hom.base := by
    unfold enter
    rw [range_ofRestrict]
    exact fun z hz ↦ block_mono J (subset_univ A) ((hr z).mp hz)
  let i := liftOfIsOpenImmersion (enter p F J) f h
  have hi : i ≫ enter p F J = f := liftOfIsOpenImmersion_fac _ _ _
  refine ⟨i, inferInstance, by rw [down, ← Category.assoc, hi, hf], ?_⟩
  intro z hz
  obtain ⟨x, hx⟩ := (hr ((enter p F J).hom.base z)).mpr hz
  refine ⟨x, (enter p F J).hom.isOpenEmbedding.injective ?_⟩
  change (i ≫ enter p F J).hom.base x = _
  rwa [hi]

theorem bounded_range {X : Aff p} (g : X.space ⟶ model p F J) :
    ∃ A : Set ℕ, A.Finite ∧ ∀ x, basePoint p F J (g.hom.base x) ∈ block J A := by
  have : CompactSpace X.space.obj := (affPoints X).symm.compactSpace
  have hc : Continuous (basePoint p F J ∘ g.hom.base) :=
    (points F p _).symm.continuous.comp ((g ≫ enter p F J).hom.base.hom.continuous)
  obtain ⟨A, hA, hs⟩ := compact_bound J (isCompact_range hc) (range_subset_iff.mpr
    fun z ↦ basePoint_mem p F J _)
  exact ⟨A, hA, fun x ↦ hs ⟨x, rfl⟩⟩

theorem unique {X : Aff p} (g h : X.space ⟶ model p F J)
    (e : g ≫ down p F J = h ≫ down p F J) : g = h := by
  obtain ⟨A, hA, ha⟩ := bounded_range p F J g
  obtain ⟨B, hB, hb⟩ := bounded_range p F J h
  obtain ⟨i, hi, he, hr⟩ := chart_lift p F J (hA.union hB)
  obtain ⟨u, rfl⟩ := (exists_comp_eq_iff_of_isOpenImmersion i g).mpr
    (range_subset_iff.mpr fun x ↦ hr _ (block_mono J subset_union_left (ha x)))
  obtain ⟨v, rfl⟩ := (exists_comp_eq_iff_of_isOpenImmersion i h).mpr
    (range_subset_iff.mpr fun x ↦ hr _ (block_mono J subset_union_right (hb x)))
  rw [Category.assoc, Category.assoc, he] at e
  have h : u = v :=
    mono_restriction F p (⟨Subtype.val, continuous_subtypeVal⟩ : C(piece (Jᶜ ∪ (A ∪ B)), K))
      (pull_surjective F _ Subtype.val_injective) (P := X.integral) (hP := X.sheafy) u v e
  rw [h]

end ScottishSixteen.Support.Perf.Remainder
end
