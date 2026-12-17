module

public import LocalPerfectoid.Questions.Q16.DoubleSheaf

/-! # Testing equality on a finite closed cover of a profinite image -/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Support.Perf

open TauCeti CategoryTheory ScottishSixteen.ProfiniteChart ScottishSixteen.Twisted
open ScottishSixteen.OpenGlue Site TopologicalSpace

variable (p : ℕ) [Fact p.Prime] (F : Type) [NontriviallyNormedField F]
    [IsUltrametricDist F] [CompleteSpace F] [CharP F p] [TauCeti.Perfectoid.IsPerfectoidField p F]
    {T : Type} [TopologicalSpace T] [CompactSpace T] [T2Space T] [TotallyDisconnectedSpace T]
    {X : Aff p} {Y : Sheaf (vTopology p) (Type 1)}

theorem closed_ext (g : X ⟶ profinite p F T) {ι : Type} [Finite ι] (D : ι → Set T)
    (hd : ∀ i, IsClosed (D i)) (hg : ∀ z, ∃ i, coord p F g z ∈ D i)
    (a b : vRep p X ⟶ Y)
    (h : ∀ (W : Aff p) (f : W ⟶ X) (i : ι), (∀ z, coord p F (f ≫ g) z ∈ D i) →
      vMap p f ≫ a = vMap p f ≫ b) : a = b := by
  let s : Sieve X := {
    arrows W f := ∃ i, ∀ z, coord p F (f ≫ g) z ∈ D i
    downward_closed := by
      rintro W Z f ⟨i, hi⟩ k
      exact ⟨i, fun z ↦ hi ((underlying p).map k z)⟩ }
  have hs : s ∈ vTopology p X := by
    intro Z k
    choose W f hf using fun i ↦ closed_cut p F (k ≫ g) (hd i)
    refine ⟨ι, inferInstance, W, f, ?_, ?_⟩
    · intro i
      refine ⟨i, ?_⟩
      intro z
      have ht : (underlying p).map (f i) z ∈ Set.range ((underlying p).map (f i)) := ⟨z, rfl⟩
      rw [hf] at ht
      exact ht
    · intro z
      obtain ⟨i, hi⟩ := hg ((underlying p).map k z)
      exact ⟨i, show z ∈ Set.range ((underlying p).map (f i)) by rw [hf]; exact hi⟩
  apply value.injective
  apply (Y.property.isSheafFor s hs).isSeparatedFor.ext
  rintro W f ⟨i, hi⟩
  rw [← value_comp, ← value_comp]
  exact congrArg value (h W f i hi)

theorem compact_locus {I : Sys} (hI : SupportIdeal I) (g : X ⟶ profinite p F K)
    (hg : ∀ z, coord p F g z ∈ locus I) :
    ∃ S ∈ I, ∀ z, coord p F g z ∈ piece S := by
  let t : X.space.obj → K := coord p F g
  have ht : Continuous t := (points F p K).symm.continuous.comp
    (show X.space ⟶ (profinite p F K).space from g).hom.base.hom.continuous
  have : CompactSpace X.space.obj := (affPoints X).symm.compactSpace
  obtain ⟨s, hs⟩ := (isCompact_range ht).elim_finite_subcover
    (fun A : I ↦ (bar A : Set K)) (fun A ↦ (bar A).isOpen)
    (by rintro _ ⟨z, rfl⟩; exact Set.mem_iUnion.mpr (Opens.mem_iSup.mp (hg z)))
  refine ⟨⋃ i : s, (i.val : Set ℕ), Site.union_mem hI _ (fun i ↦ i.val.property), ?_⟩
  intro z n hn
  have hh : pt n ∈ Set.range t := ⟨z, hn.symm⟩
  obtain ⟨A, hA⟩ := Set.mem_iUnion.mp (hs hh)
  obtain ⟨hAs, hnA⟩ := Set.mem_iUnion.mp hA
  exact Set.mem_iUnion.mpr ⟨⟨A, hAs⟩, Ultrafilter.mem_pure.mp hnA⟩

theorem swap_left_map :
    embed p F left ≫ embed p F swap = embed p F right := by
  rw [embed_comp, show swap.comp left = right from ContinuousMap.ext swap_left]

theorem swap_right_map :
    embed p F right ≫ embed p F swap = embed p F left := by
  rw [embed_comp]
  have h : swap.comp right = left := ContinuousMap.ext fun t ↦ by
    change swap (right t) = left t
    rw [← swap_left, swap_swap]
  rw [h]

theorem coord_probe (S : Set ℕ) (z) : coord p F (inc p F S) z ∈ piece S := by
  obtain ⟨t, rfl⟩ := (points F p (piece S)).surjective z
  change (points F p K).symm ((probe F p S).hom.base _) ∈ _
  rw [probe_points, Homeomorph.symm_apply_apply]
  exact t.property

end ScottishSixteen.Support.Perf
end
