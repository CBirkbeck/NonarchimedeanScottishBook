module

public import LocalPerfectoid.Questions.Q16.ClosedEqual

/-! # Computing invariance on the open overlap -/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Support.Perf

open TauCeti CategoryTheory ScottishSixteen.ProfiniteChart ScottishSixteen.Twisted
open ScottishSixteen.OpenGlue Site TopologicalSpace

variable (p : ℕ) [Fact p.Prime] (F : Type) [NontriviallyNormedField F]
    [IsUltrametricDist F] [CompleteSpace F] [CharP F p] [TauCeti.Perfectoid.IsPerfectoidField p F]
    {Y : Sheaf (vTopology p) (Type 1)} (I : Sys) (hI : SupportIdeal I)
    (u : vRep p (profinite p F Double) ⟶ Y)

def swaps : Prop :=
  ∀ (X : Aff p) (g : X ⟶ profinite p F Double),
    (∀ z, Twisted.coord (coord p F g z) ∈ locus I) →
    vMap p g ≫ u = vMap p (g ≫ embed p F swap) ≫ u

abbrev fromLeft := vMap p (embed p F left) ≫ u
abbrev fromRight := vMap p (embed p F right) ≫ u

include hI

theorem agreement_of_swaps (h : swaps p F I u) :
    I ⊆ agreement (c (J := vTopology p) p F) (fromLeft p F u) (fromRight p F u) := by
  intro S hS
  let D : Bool → Set K := fun b ↦ if b then bar S else piece ∅
  have hd : ∀ b, IsClosed (D b) := by
    rintro (_ | _)
    · exact piece_closed ∅
    · exact ultrafilter_isClosed_basic S
  have hg (z) : ∃ i, coord p F (Perf.inc p F S) z ∈ D i := by
    by_cases hm : coord p F (Perf.inc p F S) z ∈ bar S
    · exact ⟨true, hm⟩
    · refine ⟨false, ?_⟩
      intro n hn
      exact (hm (hn ▸ (show pt n ∈ bar S from
        Ultrafilter.mem_pure.mpr (coord_probe p F S z n hn)))).elim
  refine closed_ext p F (Perf.inc p F S) D hd hg _ _ ?_
  rintro W f (_ | _) hf
  · obtain ⟨k, hk⟩ := probe_factor p F (f ≫ Perf.inc p F S) (A := ∅) hf
    simp only [vMap, c, fromLeft, fromRight, section_comp_assoc]
    rw [← Category.assoc, ← Category.assoc f, ← hk, Category.assoc, Category.assoc k, branch_common]
  · have hx (z) : Twisted.coord (coord p F ((f ≫ Perf.inc p F S) ≫ embed p F left) z) ∈
        locus I := by
      rw [coord_embed, coord_left]
      exact (bar_le_iff hI S).mpr hS (hf z)
    have hh := h W _ hx
    unfold vMap at hh
    rw [Category.assoc (f ≫ Perf.inc p F S), swap_left_map] at hh
    unfold vMap c fromLeft fromRight
    rw [section_comp_assoc, section_comp_assoc, section_comp_assoc, section_comp_assoc]
    exact hh

theorem swaps_of_agreement
    (h : I ⊆ agreement (c (J := vTopology p) p F) (fromLeft p F u) (fromRight p F u)) :
    swaps p F I u := by
  intro X g hg
  have hh (z) : coord p F (g ≫ embed p F Twisted.coord) z ∈ locus I := by
    rw [coord_embed]
    exact hg z
  obtain ⟨S, hS, hs⟩ := compact_locus p F hI _ hh
  have h₀ := h hS
  change vMap p (Perf.inc p F S) ≫ fromLeft p F u =
    vMap p (Perf.inc p F S) ≫ fromRight p F u at h₀
  let D (b : Bool) : Set Double := Set.range (branch b)
  have hd (b) : IsClosed (D b) := (isCompact_range (branch b).continuous).isClosed
  have hc (z) : ∃ i, coord p F g z ∈ D i := by
    rcases covering (coord p F g z) with h | h
    · exact ⟨false, _, h⟩
    · exact ⟨true, _, h⟩
  refine closed_ext p F g D hd hc _ _ ?_
  intro W f i hf
  have hi : Function.Injective (branch i) := by
    intro a b hab
    cases i <;> exact congrArg Twisted.coord hab
  obtain ⟨k, hk⟩ := factor p F (f ≫ g) (branch i) hi hf
  have hl (z) : coord p F k z ∈ piece S := by
    have hz := hs ((underlying p).map f z)
    change coord p F ((f ≫ g) ≫ embed p F Twisted.coord) z ∈ piece S at hz
    rwa [← hk, Category.assoc, branch_coord, Category.comp_id] at hz
  obtain ⟨l, hl⟩ := probe_factor p F k hl
  have hw : vMap p k ≫ fromLeft p F u = vMap p k ≫ fromRight p F u := by
    unfold vMap at *
    rw [← hl, ← section_comp, Category.assoc, Category.assoc, h₀]
  unfold vMap
  rw [section_comp_assoc, section_comp_assoc, ← Category.assoc f, ← hk, Category.assoc]
  cases i
  · change vMap p (k ≫ embed p F left) ≫ u =
      vMap p (k ≫ embed p F left ≫ embed p F swap) ≫ u
    rw [swap_left_map]
    unfold vMap
    rw [← section_comp, ← section_comp, Category.assoc, Category.assoc]
    exact hw
  · change vMap p (k ≫ embed p F right) ≫ u =
      vMap p (k ≫ embed p F right ≫ embed p F swap) ≫ u
    rw [swap_right_map]
    unfold vMap
    rw [← section_comp, ← section_comp, Category.assoc, Category.assoc]
    exact hw.symm

end ScottishSixteen.Support.Perf
end
