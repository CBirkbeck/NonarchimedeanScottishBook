module

public import LocalPerfectoid.Questions.Q30.PairEstimate
public import LocalPerfectoid.Questions.Q30.RangePatch

/-!
# Strict approximation on the full disc at a cut

Every corrected factor is close to its original scalar word. In positive
disc degree the saving comes from the factor π in the horizontal equation.
The ultrametric product estimate is independent of word length.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty.Deformation.Range.PairedLift
open Annulus Annulus.Paired Correction Radii Disc
variable {F : Type} [Field F] {l r t : ℝ}
    (S : Shifts t) (f : ℕ → Word) (m : ℤ)

def rate (F : Type) [Field F] := max S.error ‖(term (1, 0) 1 : Fibre F t)‖

theorem rate_pos (F : Type) [Field F] : 0 < rate S F := lt_max_of_lt_left S.error_pos

theorem rate_lt (F : Type) [Field F] : rate S F < 1 := max_lt S.error_lt (pi_small _ _ _)

theorem first_bound (i : ℕ) :
    ‖(f i).eval (evenVars (F := F) t t i) - (part S f m F t t i).1‖ ≤ S.error := by
  unfold part Shifts.pair wordPair
  dsimp only
  rw [sub_sub_cancel]
  exact change_bound (X := evenVars t t i ∘ tagged) (fun _ ↦ const_le _) gauss _
    (S.H i) (S.N i) (f i) (fun h ↦ (S.lower i h).2) (fun h ↦ (S.upper i h).2)

theorem second_bound (i : ℕ) : ‖(part S f m F t t i).2‖ ≤ rate S F := by
  rcases lt_or_ge (s i) t with hi | hi
  · simpa [part, Shifts.pair, wordPair, hi] using (rate_pos S F).le
  rw [← part_rule S f m i hi (fun _ ↦ le_rfl)]
  have h : ‖(part S f m F t t i).1‖ ≤ 1 := by
    have h₁ : ‖(f i).eval (evenVars (F := F) t t i)‖ ≤ 1 :=
      Correction.coeff_bound (fun _ ↦ const_le _) _
    have h₂ := (first_bound (F := F) S f m i).trans S.error_lt.le
    simpa only [sub_sub_cancel] using norm_diff_le h₁ h₂
  have he : ‖δ i hi (part S f m F t t i).1‖ ≤ 1 := (D_bound ..).trans h
  exact (norm_mul_le_of_le le_rfl he).trans ((mul_one _).le.trans (le_max_right ..))

theorem linear_error (hl : l ≤ t) (hr : t ≤ r) (i : ℕ) :
    ‖C ((f i).eval (evenVars (F := F) t t i)) -
      rawRes hl le_rfl hr (linear S f m F l r i)‖ ≤ rate S F := by
  apply Disc.norm_le
  intro n
  rw [map_sub, entry_C, raw_entry]
  change ‖_ - atRadius hl hr (linear S f m F l r i) n‖ ≤ _
  match n with
  | 0 =>
    rw [ite_eq_left rfl, at_zero]
    exact (first_bound S f m i).trans (le_max_left ..)
  | 1 =>
    rw [ite_eq_right (by decide), zero_sub, norm_neg, at_one]
    exact (norm_mul_le_of_le (const_le _) (second_bound S f m i)).trans (one_mul _).le
  | n + 2 =>
    rw [ite_eq_right (by omega), at_more, sub_zero, norm_zero]
    exact (rate_pos S F).le

theorem rawRes_C (hl : l ≤ t) (hr : t ≤ r) (z : SectionRing F l r) :
    rawRes hl le_rfl hr (C z) = C (ev hl hr z) := by
  apply Disc.ext
  intro n
  rw [raw_entry, entry_C, entry_C]
  split
  · rfl
  exact map_zero _

theorem full_error (z : Residue F) (E : Finset ℕ) (d : ℤ) (hl : l ≤ t) (hr : t ≤ r) :
    ‖C (raw (t := t) z E f d m) - rawRes hl le_rfl hr (packet S f m z E d l r)‖ ≤
      rate S F * Real.exp (t * m - d) := by
  let x (i : ℕ) := C ((f i).eval (evenVars (F := F) t t i))
  let y (i : ℕ) := rawRes hl le_rfl hr (linear S f m F l r i)
  have hx (i : ℕ) (_ : i ∈ E) : ‖x i‖ ≤ 1 := by
    unfold x
    rw [norm_C]
    exact Correction.coeff_bound (fun _ ↦ const_le _) _
  have hp := prod_error x (fun i ↦ x i - y i) E (rate_pos S F).le (rate_lt S F).le hx
    (fun i _ ↦ linear_error S f m hl hr i)
  simp only [sub_sub_cancel] at hp
  have he : raw (t := t) z E f d m = term (d, m) z *
      ∏ i ∈ E, (f i).eval (evenVars t t i) := by
    rw [raw, term_const, term_const (d, m) z, map_mul, map_prod, mul_assoc]
    simp only [Word.eval, map_list_prod, List.map_map, evenVars]
  rw [he, packet, map_mul, map_prod, map_mul, rawRes_C, ev_term, map_prod, ← mul_sub,
    mul_comm (rate S F)]
  apply norm_mul_le_of_le _ hp
  rw [norm_C, term_const, ← power_eq]
  exact (norm_mul_le_of_le (gauss d m) (const_le z)).trans (mul_one _).le

end ScottishThirty.Deformation.Range.PairedLift
end
