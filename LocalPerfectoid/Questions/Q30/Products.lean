module

public import LocalPerfectoid.Questions.Q30.Principal

/-! # Products of elements with prescribed linear coefficients -/

@[expose] public section
noncomputable section
namespace ScottishThirty.Graph.Ambient
open Finset

variable {K : Type} [NormedCommRing K] [IsUltrametricDist K]

/-- Multiplying elements with distinct coordinate linear parts determines
every coefficient up to the number of factors. -/
theorem prod_coeff_le (f : ℕ → Ambient K) (hf : ∀ i, coeff (f i) ∅ = 0)
    (hs : ∀ i j, coeff (f i) {j} = if i = j then 1 else 0) (s t : Finset ℕ)
    (ht : t.card ≤ s.card) :
    coeff (∏ i ∈ s, f i) t = if t = s then 1 else 0 := by
  induction s using Finset.induction_on generalizing t with
  | empty => rw [prod_empty, coeff_one]
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi] at ht
    rw [prod_insert hi, coeff_mul]
    have vanish (u : Finset ℕ) (hu : u ∈ t.powerset)
        (hne : u ≠ {i} ∨ t ≠ insert i s) :
        coeff (f i) u * coeff (∏ j ∈ s, f j) (t \ u) = 0 := by
      by_cases he : u = ∅
      · rw [he, hf, zero_mul]
      have hsub := mem_powerset.mp hu
      have hcard := card_sdiff_add_card_eq_card hsub
      have hpos := card_pos.mpr (ne_empty_iff_nonempty.mp he)
      rw [ih _ (by omega)]
      split
      · rename_i h
        rw [h] at hcard
        obtain ⟨j, rfl⟩ := card_eq_one.mp (show u.card = 1 by omega)
        have hji : i ≠ j := by
          rintro rfl
          have hmem : i ∈ t := hsub (mem_singleton_self i)
          rw [sdiff_singleton_eq_erase] at h
          exact (hne.resolve_left (fun h ↦ h rfl)) (by rw [← h, insert_erase hmem])
        rw [hs, ite_eq_right hji, zero_mul]
      · rw [mul_zero]
    by_cases h : t = insert i s
    · rw [ite_eq_left h, sum_eq_single_of_mem {i} (mem_powerset.mpr
        (singleton_subset_iff.mpr (by rw [h]; exact mem_insert_self _ _)))
        (fun u hu hne ↦ vanish u hu (Or.inl hne))]
      rw [h, sdiff_singleton_eq_erase, erase_insert hi, ih _ le_rfl, hs]
      simp
    · rw [ite_eq_right h]
      exact sum_eq_zero fun u hu ↦ vanish u hu (Or.inr h)

theorem prod_top (f : ℕ → Ambient K) (hf : ∀ i, coeff (f i) ∅ = 0)
    (hs : ∀ i j, coeff (f i) {j} = if i = j then 1 else 0) (s : Finset ℕ) :
    coeff (∏ i ∈ s, f i) s = 1 := by
  rw [prod_coeff_le f hf hs s s le_rfl, ite_eq_left rfl]

end ScottishThirty.Graph.Ambient
end
