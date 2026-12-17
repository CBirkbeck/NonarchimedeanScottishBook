module

public import LocalPerfectoid.Questions.Q16.ProProbe
public import LocalPerfectoid.Questions.Q16.AtlasCriteria

/-! # The locally profinite model realized inside a single adic chart

Take an open in the profinite disjoint sum of the large compact piece
and another Stone space. Keep just the exceptional isolated points
in the second summand. Each finite enlargement of the first summand
gives an affinoid chart with an actual pro-étale projection.
-/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Support.Perf.Remainder

open TauCeti TauCeti.AdicSpace CategoryTheory Site Set ScottishSixteen.ProfiniteChart
open TopologicalSpace

variable (J : Set ℕ)

abbrev Whole := ↥(piece Jᶜ) ⊕ K

def π : C(Whole J, K) := ⟨Sum.elim Subtype.val id,
  continuous_sum_dom.mpr ⟨continuous_subtypeVal, continuous_id⟩⟩

def block (A : Set ℕ) : Set (Whole J) :=
  range Sum.inl ∪ (Sum.inr ∘ pt) '' (A ∩ J)

theorem block_open (A : Set ℕ) : IsOpen (block J A) := by
  rw [block, image_comp]
  apply isOpen_range_inl.union
  apply isOpenMap_inr
  apply isOpen_iff_forall_mem_open.mpr
  rintro _ ⟨n, hn, rfl⟩
  exact ⟨{pt n}, singleton_subset_iff.mpr ⟨n, hn, rfl⟩, pt_open n, rfl⟩

theorem block_clopen {A : Set ℕ} (ha : A.Finite) : IsClopen (block J A) :=
  ⟨((isCompact_range continuous_inl).union
    ((ha.inter_of_left J).image _).isCompact).isClosed, block_open J A⟩

theorem block_mono {A B : Set ℕ} (h : A ⊆ B) : block J A ⊆ block J B :=
  union_subset_union Subset.rfl (image_mono (fun _ hx ↦ ⟨h hx.1, hx.2⟩))

theorem π_inj {A : Set ℕ} : InjOn (π J) (block J A) := by
  rintro _ (⟨x, rfl⟩ | ⟨n, hn, rfl⟩) _ (⟨y, rfl⟩ | ⟨m, hm, rfl⟩) h
  · exact congrArg Sum.inl (Subtype.ext h)
  · exact (x.property m h.symm hm.2).elim
  · exact (y.property n h hn.2).elim
  · exact congrArg Sum.inr h

theorem image_block (A : Set ℕ) : π J '' block J A = piece (Jᶜ ∪ A) := by
  ext z
  constructor
  · rintro ⟨_, (⟨x, rfl⟩ | ⟨n, hn, rfl⟩), rfl⟩
    · exact fun m h ↦ Or.inl (x.property m h)
    · exact pt_piece.mpr (Or.inr hn.1)
  · intro hz
    by_cases h : z ∈ piece Jᶜ
    · exact ⟨_, Or.inl ⟨⟨z, h⟩, rfl⟩, rfl⟩
    change ¬ ∀ n, pt n = z → n ∈ Jᶜ at h
    push Not at h
    obtain ⟨n, rfl, hn⟩ := h
    have hj : n ∈ J := by simpa using hn
    exact ⟨_, Or.inr ⟨n, ⟨(pt_piece.mp hz).resolve_left (fun h ↦ h hj), hj⟩, rfl⟩, rfl⟩

theorem block_homeo {A : Set ℕ} (ha : A.Finite) :
    ∃ e : block J A ≃ₜ piece (Jᶜ ∪ A), ∀ z, (e z).val = π J z.val := by
  have : CompactSpace (block J A) :=
    isCompact_iff_compactSpace.mp (block_clopen J ha).isClosed.isCompact
  let f : block J A → piece (Jᶜ ∪ A) := fun z ↦
    ⟨π J z.val, by rw [← image_block]; exact mem_image_of_mem _ z.property⟩
  have hf : Function.Bijective f := by
    refine ⟨fun x y h ↦ Subtype.ext (π_inj J x.property y.property (congrArg Subtype.val h)), ?_⟩
    rintro ⟨y, hy⟩
    rw [← image_block] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨⟨x, hx⟩, rfl⟩
  let e := Equiv.ofBijective f hf
  have he : Continuous e := ((π J).continuous.comp continuous_subtypeVal).subtype_mk _
  exact ⟨he.homeoOfEquivCompactToT2, fun _ ↦ rfl⟩

theorem cover (z : Whole J) (hz : z ∈ block J univ) :
    ∃ d : Finset ℕ, z ∈ block J d := by
  classical
  rcases hz with ⟨x, rfl⟩ | ⟨n, hn, rfl⟩
  · exact ⟨∅, Or.inl ⟨x, rfl⟩⟩
  · exact ⟨{n}, Or.inr ⟨n, ⟨by simp, hn.2⟩, rfl⟩⟩

theorem compact_bound {C : Set (Whole J)} (hc : IsCompact C) (h : C ⊆ block J univ) :
    ∃ A : Set ℕ, A.Finite ∧ C ⊆ block J A := by
  obtain ⟨s, hs⟩ := hc.elim_finite_subcover (fun d : Finset ℕ ↦ block J d)
    (fun d ↦ block_open J _) (fun z hz ↦ mem_iUnion.mpr (cover J z (h hz)))
  refine ⟨⋃ d : s, (d.val : Set ℕ), Set.finite_iUnion fun d ↦ d.val.finite_toSet, ?_⟩
  intro z hz
  obtain ⟨d, hd⟩ := mem_iUnion.mp (hs hz)
  obtain ⟨hi, hh⟩ := mem_iUnion.mp hd
  exact block_mono J (subset_iUnion _ (⟨d, hi⟩ : s)) hh

end ScottishSixteen.Support.Perf.Remainder
end
