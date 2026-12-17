module

public import LocalPerfectoid.Questions.Q16.Diamonds
public import LocalPerfectoid.Questions.Q16.SixteenNextDescent
public import Mathlib.Data.Nat.Pairing

/-! # A countably generated example with no categorical quotient

Number the principal points by pairs of naturals. Take the ideal
of subsets supported in finitely many rows. No member dominates
all the others modulo finite sets, and the same holds for the orthogonal.
-/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Support.Perf

open TauCeti CategoryTheory Limits Site Set ScottishSixteen.Twisted

def rows (n : ℕ) : Set ℕ := {i | (Nat.unpair i).1 ≤ n}
def boundedRows : Sys := {S | ∃ n, S ⊆ rows n}

theorem rows_mono : Monotone rows := fun _ _ h _ hx ↦ le_trans hx h

theorem boundedRows_ideal : SupportIdeal boundedRows where
  fin := by
    intro S hS
    obtain ⟨n, hn⟩ := (hS.image (fun i ↦ (Nat.unpair i).1)).bddAbove
    exact ⟨n, fun i hi ↦ hn ⟨i, hi, rfl⟩⟩
  lower := by
    rintro S T h ⟨n, hn⟩
    exact ⟨n, h.trans hn⟩
  union := by
    rintro S T ⟨m, hm⟩ ⟨n, hn⟩
    exact ⟨max m n, union_subset (hm.trans (rows_mono (le_max_left m n)))
      (hn.trans (rows_mono (le_max_right m n)))⟩

theorem boundedRows_not_top : ¬ HasTop boundedRows := by
  rintro ⟨A, ⟨n, hA⟩, ha⟩
  have h := ha (rows (n + 1)) ⟨_, subset_rfl⟩
  apply (infinite_range_of_injective (f := Nat.pair (n + 1))
    (fun _ _ h ↦ (Nat.pair_eq_pair.mp h).2))
  apply h.subset
  rintro _ ⟨i, rfl⟩
  refine ⟨by simp [rows], fun hi ↦ ?_⟩
  simpa [rows] using hA hi

theorem boundedRows_proper : univ ∉ boundedRows := by
  intro h
  exact boundedRows_not_top ⟨univ, h, fun _ _ ↦ by simp⟩

theorem orth_boundedRows_not_top : ¬ HasTop (orth boundedRows) :=
  fun h ↦ boundedRows_not_top ((countable_criteria boundedRows_ideal rows_mono
    (fun n ↦ ⟨n, subset_rfl⟩) (fun _ hs ↦ hs)).mp h)

variable (p : ℕ) [Fact p.Prime] (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F]
    [CompleteSpace F] [CharP F p] [TauCeti.Perfectoid.IsPerfectoidField p F]

/-- The action admits no categorical quotient in the full subcategory
of v-sheaves with a perfectoid pro-étale atlas. Its ambient v-sheaf
coequalizer exists but admits no such presentation. -/
theorem no_diamond_quotient :
    CompactSpace (actionSpace F p boundedRows).obj ∧
    ¬ QuasiSeparatedSpace (actionSpace F p boundedRows).obj ∧
    Diamond ((space p).obj (actionSpace F p boundedRows)) ∧
    ∃ σ : actionSpace F p boundedRows ⟶ actionSpace F p boundedRows,
      σ ≫ σ = 𝟙 _ ∧ σ ≠ 𝟙 _ ∧
      (¬ ∃ (Q : Sheaf (vTopology p) (Type 1)) (_ : Diamond Q)
        (r : (space p).obj (actionSpace F p boundedRows) ⟶ Q),
        UniversalQuotient Diamond ((space p).map σ) r) ∧
      ∃ (Q : Sheaf (vTopology p) (Type 1))
        (q : (space p).obj (actionSpace F p boundedRows) ⟶ Q),
        UniversalQuotient (fun _ ↦ True) ((space p).map σ) q ∧ ¬ Diamond Q := by
  obtain ⟨σ, hσ, hl, hr⟩ := involution F p boundedRows
  obtain ⟨q, hq, _⟩ := v_quotient p F boundedRows boundedRows_ideal σ hl hr
  obtain ⟨ha, hc⟩ := diamond_criteria p F boundedRows boundedRows_ideal σ hl hr
  exact ⟨action_compact F p _, action_not_quasiSeparated F p _ boundedRows_ideal boundedRows_proper,
    (action_pro p F _).diamond, σ, hσ,
    action_nontrivial F p _ boundedRows_proper boundedRows_ideal σ hl,
    fun h ↦ orth_boundedRows_not_top (hc.mp h), _, q, hq, fun h ↦ boundedRows_not_top (ha.mp h)⟩

theorem separate_diamond_quotient :
    Diamond ((space p).obj (actionSpace F p omitted)) ∧
    Diamond (vRep p (profinite p F K)) ∧
    ∃ σ : actionSpace F p omitted ⟶ actionSpace F p omitted,
      σ ≫ σ = 𝟙 _ ∧ σ ≠ 𝟙 _ ∧
      UniversalQuotient Diamond ((space p).map σ) ((space p).map (project F p omitted)) ∧
      ∃ (Q : Sheaf (vTopology p) (Type 1)) (q : (space p).obj (actionSpace F p omitted) ⟶ Q),
        UniversalQuotient (fun _ ↦ True) ((space p).map σ) q ∧ ¬ Diamond Q := by
  obtain ⟨σ, hσ, hn, _, h, q₀, q, hq, hp⟩ := strict_separation_action p F
  exact ⟨(action_pro p F _).diamond, (pro_affinoid _).diamond, σ, hσ, hn,
    ⟨h.1, fun Y hY ↦ h.2 Y hY.presentation.atlas⟩, q₀, q, hq, fun h ↦ hp h.presentation⟩

end ScottishSixteen.Support.Perf
end
