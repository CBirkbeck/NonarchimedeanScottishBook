module

public import LocalPerfectoid.Questions.Q15.HahnDense

/-! # Perfection of the field of fractions of bounded supports -/

@[expose] public section
noncomputable section
namespace ScottishFifteen.Hahn
open HahnSeries

variable {k : Type} [Field k]

/-- Every exponent in the nth power of a strict truncation is below n
times the cutoff. -/
private lemma trunc_pow_lt (x : HahnSeries ℝ k) (r : ℝ) (n : ℕ) (hn : n ≠ 0)
    {s : ℝ} (hs : s ∈ ((truncLT r x) ^ n).support) : s < n * r := by
  induction n generalizing s with
  | zero => exact (hn rfl).elim
  | succ n ih =>
    by_cases hz : n = 0
    · rw [hz, zero_add, pow_one, support_truncLT] at hs
      rw [hz, zero_add, Nat.cast_one, one_mul]
      exact hs.2
    rw [pow_succ] at hs
    obtain ⟨a, ha, b, hb, rfl⟩ := support_mul_subset hs
    rw [support_truncLT] at hb
    rw [Nat.cast_succ, add_mul, one_mul]
    exact add_lt_add (ih hz ha) hb.2

variable (p : ℕ) [hp : Fact p.Prime]

/-- In characteristic p, the pth power of the discarded tail starts at
p times its order and cannot cancel against the truncated part. -/
theorem bdd_of_pow [CharP k p] (x : HahnSeries ℝ k) (h : BddAbove (x ^ p).support) :
    BddAbove x.support := by
  have := characteristic p k
  obtain ⟨b, hb⟩ := h
  have hp' : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
  let r := b / p + 1
  have hbr : b < p * r := by
    unfold r
    rw [mul_add, mul_div_cancel₀ _ hp'.ne', mul_one]
    exact lt_add_of_pos_right _ hp'
  let y := x - truncLT r x
  have hz : y = 0 := by
    by_contra hy
    have hyo : r ≤ y.order := by
      by_contra! ht
      apply hy
      apply coeff_order_eq_zero.mp
      change (x - truncLT r x).coeff y.order = 0
      rw [coeff_sub, coeff_truncLT_of_lt ht, sub_self]
    have hpow : (y ^ p).order ∈ (y ^ p).support :=
      (mem_support _ _).mpr (fun h0 ↦ pow_ne_zero _ hy (coeff_order_eq_zero.mp h0))
    have ho : p * r ≤ (y ^ p).order := by
      rw [order_pow, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left hyo hp'.le
    have hh : (y ^ p).order ∈ (x ^ p - (truncLT r x) ^ p).support := by
      rw [← sub_pow_char]
      exact hpow
    rcases support_sub_subset _ _ hh with h₁ | h₂
    · exact hbr.not_ge (ho.trans (hb h₁))
    · exact ho.not_gt (trunc_pow_lt x r p hp.out.ne_zero h₂)
  have he : x = truncLT r x := sub_eq_zero.mp hz
  rw [he, support_truncLT]
  exact ⟨r, fun _ h ↦ h.2.le⟩

/-- A denominator clearing the support of z also works for its pth
root, since the pth power of the cleared root has bounded support. -/
theorem perfect_L (k : Type) [Field k] [CharP k p] [PerfectRing k p] :
    PerfectRing (L k) p := by
  have := characteristic p k
  have := perfect p k
  have := char_L p k
  apply PerfectRing.ofSurjective
  intro z
  obtain ⟨y, hy⟩ := surjective_frobenius (HahnSeries ℝ k) p (z : HahnSeries ℝ k)
  change y ^ p = (z : HahnSeries ℝ k) at hy
  obtain ⟨x, hx, hxb, hxz⟩ := mem_L.mp z.property
  have hym : y ∈ L k := by
    refine mem_L.mpr ⟨x, hx, hxb, bdd_of_pow p _ ?_⟩
    rw [mul_pow, hy, ← pow_sub_one_mul hp.out.ne_zero x, mul_assoc]
    exact (B k).mul_mem ((B k).pow_mem hxb _) hxz
  exact ⟨⟨y, hym⟩, Subtype.ext hy⟩

end ScottishFifteen.Hahn
end
