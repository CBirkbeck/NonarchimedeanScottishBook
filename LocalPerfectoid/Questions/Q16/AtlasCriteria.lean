module

public import LocalPerfectoid.Questions.Q16.Separation
public import LocalPerfectoid.Questions.Q16.RelationModel

/-! # Exact criteria in the full subcategory of targets admitting an atlas

The obstruction only requires that the relations have open affinoid
charts. In the opposite direction, all model relation charts are
closed inclusions between profinite perfectoid charts.
-/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Support.Perf

open TauCeti CategoryTheory Site Set ScottishSixteen.Twisted

theorem ideal_away (J : Set ℕ) : SupportIdeal (away J) where
  fin hs := hs.inter_of_left _
  lower h hs := Set.Finite.subset hs (fun _ hx ↦ ⟨h hx.1, hx.2⟩)
  union := by
    intro S T hs ht
    change ((S ∪ T) ∩ J).Finite
    rw [union_inter_distrib_right]
    exact Set.Finite.union hs ht

variable (p : ℕ) [Fact p.Prime] (F : Type) [NontriviallyNormedField F]
    [IsUltrametricDist F] [CompleteSpace F] [CharP F p] [TauCeti.Perfectoid.IsPerfectoidField p F]

theorem atlas_tests : Tests (c (J := vTopology p) p F) (fun Y ↦ Nonempty (Atlas Y)) where
  geometric := by
    rintro Y ⟨M⟩ a b h
    exact Atlas.geometric p M F a b h
  models J := ⟨vGluing p F _ (ideal_away J), gluing_atlas p F (ideal_away J)
    ((realized_iff_top (ideal_away J)).mp (realized_iff.mpr ⟨J, rfl⟩))⟩

theorem atlas_iff (I : Sys) (hI : SupportIdeal I) :
    Nonempty (Atlas (vGluing p F I hI).Q) ↔ HasTop I := by
  refine ⟨?_, gluing_atlas p F hI⟩
  rintro ⟨M⟩
  by_contra hn
  exact (no_atlas p F hI hn).false M

theorem categorical_atlas_iff (I : Sys) (hI : SupportIdeal I)
    (σ : actionSpace F p I ⟶ actionSpace F p I)
    (hl : sheet F p I false ≫ σ = sheet F p I true)
    (hr : sheet F p I true ≫ σ = sheet F p I false) :
    (∃ (Q : Sheaf (vTopology p) (Type 1)) (_ : Nonempty (Atlas Q))
      (r : (space p).obj (actionSpace F p I) ⟶ Q),
      UniversalQuotient (fun Y ↦ Nonempty (Atlas Y)) ((space p).map σ) r) ↔ HasTop (orth I) :=
  categorical_criterion p F I hI σ hl hr (atlas_tests p F)

theorem strict_separation_action :
    ∃ σ : actionSpace F p omitted ⟶ actionSpace F p omitted,
      σ ≫ σ = 𝟙 _ ∧ σ ≠ 𝟙 _ ∧
      HasPresentation (vRep p (profinite p F K)) ∧
      UniversalQuotient (fun Y ↦ Nonempty (Atlas Y)) ((space p).map σ)
        ((space p).map (project F p omitted)) ∧
      ∃ (Q : Sheaf (vTopology p) (Type 1))
        (q : (space p).obj (actionSpace F p omitted) ⟶ Q),
        UniversalQuotient (fun _ ↦ True) ((space p).map σ) q ∧ ¬ HasPresentation Q := by
  obtain ⟨σ, hσ, hl, hr⟩ := involution F p omitted
  obtain ⟨q, hq, _⟩ := v_quotient p F omitted omitted_ideal σ hl hr
  exact ⟨σ, hσ, action_nontrivial F p omitted (fun h ↦ h Filter.univ_mem) omitted_ideal σ hl,
    hasPresentation_affinoid _, projection_universal p F σ hl hr, _, q, hq, no_presentation p F⟩

end ScottishSixteen.Support.Perf
end
