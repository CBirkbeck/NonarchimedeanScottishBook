module

public import LocalPerfectoid.Questions.Q16.AffFibres
public import LocalPerfectoid.Questions.Q16.ClosedEqual

/-! # Compact images in the agreement ideal -/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Support.Perf

open TauCeti CategoryTheory ScottishSixteen.ProfiniteChart Site Set

variable (p : ℕ) [Fact p.Prime] (F : Type) [NontriviallyNormedField F]
    [IsUltrametricDist F] [CompleteSpace F] [CharP F p] [TauCeti.Perfectoid.IsPerfectoidField p F]
    {Y : Sheaf (vTopology p) (Type 1)}

theorem binary_ext {X Z W : Aff p} (f : X ⟶ W) (g : Z ⟶ W)
    (hs : ∀ z, z ∈ range (ptMap f) ∨ z ∈ range (ptMap g))
    (a b : vRep p W ⟶ Y) (hf : vMap p f ≫ a = vMap p f ≫ b)
    (hg : vMap p g ≫ a = vMap p g ≫ b) : a = b := by
  let T : Bool → Aff p := fun i ↦ if i then Z else X
  let u : ∀ i, T i ⟶ W := fun i ↦ by cases i; exact f; exact g
  have h : Sieve.ofArrows _ u ∈ vTopology p W := by
    apply (cover_iff _ _).mpr
    refine ⟨Bool, inferInstance, T, u, ?_, ?_⟩
    · intro i
      exact ⟨_, 𝟙 _, u i, Presieve.ofArrows.mk i, Category.id_comp _⟩
    · intro z
      rcases hs z with h | h
      · exact ⟨false, h⟩
      · exact ⟨true, h⟩
  exact Site.cover_ext u h a b (fun i ↦ by cases i; exact hf; exact hg)

theorem coord_inc (S : Set ℕ) (t : piece S) :
    coord p F (inc p F S) (points F p (piece S) t) = t.val := by
  change (points F p K).symm ((probe F p S).hom.base _) = _
  rw [probe_points, Homeomorph.symm_apply_apply]

theorem coord_inc_inj (S : Set ℕ) : Function.Injective (coord p F (inc p F S)) := by
  intro x y h
  obtain ⟨x, rfl⟩ := (points F p (piece S)).surjective x
  obtain ⟨y, rfl⟩ := (points F p (piece S)).surjective y
  rw [coord_inc, coord_inc] at h
  exact congrArg (points F p (piece S)) (Subtype.ext h)

theorem inc_range (S : Set ℕ) : range (coord p F (inc p F S)) = piece S := by
  refine Subset.antisymm (range_subset_iff.mpr (coord_probe p F S)) ?_
  exact fun x hx ↦ ⟨_, coord_inc p F S ⟨x, hx⟩⟩

variable (a b : vRep p (profinite p F K) ⟶ Y)

abbrev agrees := agreement (c (J := vTopology p) p F) a b

theorem mem_agrees {X Z : Aff p} (f : X ⟶ profinite p F K) (g : Z ⟶ profinite p F K)
    (hf : vMap p f ≫ a = vMap p f ≫ b) (hg : vMap p g ≫ a = vMap p g ≫ b)
    (S : Set ℕ) (hs : range (coord p F f) ∪ range (coord p F g) = piece S) :
    S ∈ agrees p F a b := by
  obtain ⟨u, hu⟩ := probe_factor p F f (A := S) (fun z ↦ hs ▸ Or.inl ⟨z, rfl⟩)
  obtain ⟨v, hv⟩ := probe_factor p F g (A := S) (fun z ↦ hs ▸ Or.inr ⟨z, rfl⟩)
  have h (z) : z ∈ range (ptMap u) ∨ z ∈ range (ptMap v) := by
    have hm := coord_probe p F S z
    rw [← hs, ← hu, ← hv] at hm
    rcases hm with ⟨x, hx⟩ | ⟨y, hy⟩
    · exact Or.inl ⟨x, coord_inc_inj p F S hx⟩
    · exact Or.inr ⟨y, coord_inc_inj p F S hy⟩
  change vMap p (inc p F S) ≫ a = vMap p (inc p F S) ≫ b
  refine binary_ext p u v h _ _ ?_ ?_
  · unfold vMap
    rw [section_comp_assoc, section_comp_assoc, hu]
    exact hf
  · unfold vMap
    rw [section_comp_assoc, section_comp_assoc, hv]
    exact hg

theorem ideal_agrees (h : ∀ S : Set ℕ, S.Finite → S ∈ agrees p F a b) :
    SupportIdeal (agrees p F a b) where
  fin := h _
  lower := by
    intro S T hs ht
    obtain ⟨u, hu⟩ := probe_factor p F (inc p F S) (A := T)
      (fun z n hn ↦ hs (coord_probe p F S z n hn))
    change vMap p (inc p F T) ≫ a = vMap p (inc p F T) ≫ b at ht
    change vMap p (inc p F S) ≫ a = vMap p (inc p F S) ≫ b
    unfold vMap at *
    rw [← hu, ← section_comp, Category.assoc, Category.assoc, ht]
  union := by
    intro S T hs ht
    apply mem_agrees p F a b (inc p F S) (inc p F T) hs ht
    rw [inc_range, inc_range]
    ext z
    by_cases hx : ∃ n, pt n = z
    · obtain ⟨n, rfl⟩ := hx
      simp
    · exact iff_of_true (Or.inl (fun n hn ↦ (hx ⟨n, hn⟩).elim)) (fun n hn ↦ (hx ⟨n, hn⟩).elim)

def principalImage {X : Aff p} (f : X ⟶ profinite p F K) : Set ℕ :=
  pt ⁻¹' range (coord p F f)

theorem principal_mem (h₀ : ∅ ∈ agrees p F a b) {X : Aff p} (f : X ⟶ profinite p F K)
    (hf : vMap p f ≫ a = vMap p f ≫ b) : principalImage p F f ∈ agrees p F a b := by
  apply mem_agrees p F a b f (inc p F ∅) hf h₀
  rw [inc_range]
  ext z
  by_cases hx : ∃ n, pt n = z
  · obtain ⟨n, rfl⟩ := hx
    simp [principalImage]
  · exact iff_of_true (Or.inr (fun n hn ↦ (hx ⟨n, hn⟩).elim)) (fun n hn ↦ (hx ⟨n, hn⟩).elim)

end ScottishSixteen.Support.Perf
end
