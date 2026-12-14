module

public import LocalPerfectoid.Shared.NineBound

@[expose] public section

/-! # Detecting an unbounded family of square-zero elements on a chart -/

namespace ScottishNine
open TauCeti.Localization

variable {B : Type*} [CommRing B]

/-- A fraction in the model B[π/s] can be cleared with a numerator
in the corresponding power of the two-generated ideal. -/
private theorem clear_model (π s : B) (y : Localization.Away s)
    (hy : y ∈ chart {π} s) :
    ∃ k : ℕ, ∃ b ∈ (Ideal.span ({s,π} : Set B))^k,
      y * (algebraMap B _ s)^k = algebraMap B _ b := by
  let I := Ideal.span ({s,π} : Set B)
  have hs : s ∈ I := Ideal.subset_span (by simp)
  let i := algebraMap B (Localization.Away s)
  induction hy using Algebra.adjoin_induction with
  | mem y h =>
    obtain ⟨⟨a,ha⟩,rfl⟩ := h
    have he : a = π := Finset.mem_singleton.mp ha
    subst a
    exact ⟨1, π, by rw [pow_one]; exact Ideal.subset_span (by simp), by simpa only [pow_one] using
      (divBy_mul_algebraMap (S := Localization.Away s) π s)⟩
  | algebraMap b => exact ⟨0,b,by simp,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨j,a,ha,hx⟩ := hx
    obtain ⟨k,b,hb,hy⟩ := hy
    refine ⟨j+k, a*s^k + b*s^j, Ideal.add_mem _ ?_ ?_, ?_⟩
    · rw [pow_add]
      exact Ideal.mul_mem_mul ha (Ideal.pow_mem_pow hs k)
    · rw [add_comm j, pow_add]
      exact Ideal.mul_mem_mul hb (Ideal.pow_mem_pow hs j)
    · rw [add_mul, pow_add, ← mul_assoc, hx, mul_comm (i s ^ j), ← mul_assoc y,
        hy, map_add, map_mul, map_mul, map_pow, map_pow]
  | mul x y _ _ hx hy =>
    obtain ⟨j,a,ha,hx⟩ := hx
    obtain ⟨k,b,hb,hy⟩ := hy
    refine ⟨j+k,a*b,by rw [pow_add]; exact Ideal.mul_mem_mul ha hb, ?_⟩
    rw [pow_add, mul_mul_mul_comm, hx, hy, map_mul]

/-- Membership of π^d w/s^(d+2) in the model forces a congruence upstairs. -/
private theorem denominator_congruence (π s w : B) (d : ℕ) (z : Localization.Away s)
    (he : z * (algebraMap B _ s)^(d+2) = algebraMap B _ w)
    (hz : (algebraMap B _ π)^d * z ∈ chart {π} s) :
    ∃ (l : ℕ) (a b : B), a*s^(l+1) + b*π^(d+1) = s^l * (π^d * w) := by
  let i := algebraMap B (Localization.Away s)
  let I := Ideal.span ({s,π} : Set B)
  have hs : s ∈ I := Ideal.subset_span (by simp)
  obtain ⟨k,b,hb,he'⟩ := clear_model π s _ hz
  have eq : i (s^k * (π^d * w)) = i (b * s^(d+2)) := by
    rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_pow]
    rw [← he, ← mul_assoc (i π ^ d), ← mul_assoc, mul_comm (i s ^ k), he']
  obtain ⟨⟨_,r,rfl⟩,hr⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers s)
    (Localization.Away s)).mp eq
  change s^r * (s^k * (π^d * w)) = s^r * (b * s^(d+2)) at hr
  rw [← mul_assoc, ← pow_add] at hr
  have hm : s^(r+k) * (π^d*w) ∈ I^((r+k+1)+(d+1)) := by
    rw [hr, show r+k+1+(d+1) = r+(k+(d+2)) by omega, pow_add, pow_add I k]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hs r)
      (Ideal.mul_mem_mul hb (Ideal.pow_mem_pow hs _))
  unfold I at hm
  rw [Ideal.span_insert] at hm
  have ht := Ideal.sup_pow_add_le_pow_sup_pow hm
  rw [Ideal.span_singleton_pow, Ideal.span_singleton_pow, ← Ideal.span_insert] at ht
  exact ⟨r+k, Ideal.mem_span_pair.mp ht⟩

/-- If the chart is uniform, a single exponent works for *all*
square-zero elements on the source ring. -/
theorem forced_congruence {π s : B} (h : Bound π {π} s) :
    ∃ d : ℕ, ∀ w : B, w*w = 0 →
      ∃ (l : ℕ) (a b : B), a*s^(l+1) + b*π^(d+1) = s^l * (π^d * w) := by
  obtain ⟨d,hd⟩ := h
  refine ⟨d,fun w hw => ?_⟩
  let i := algebraMap B (Localization.Away s)
  let z := i w * (IsLocalization.Away.invSelf s : Localization.Away s)^(d+2)
  have hz : z * i s ^ (d+2) = i w := by
    unfold z i
    rw [mul_assoc, ← mul_pow, mul_comm (IsLocalization.Away.invSelf s),
      IsLocalization.Away.mul_invSelf, one_pow, mul_one]
  apply denominator_congruence π s w d z hz
  apply hd
  refine ⟨d+2,?_⟩
  have hπ : divBy π s ∈ chart {π} s := Algebra.subset_adjoin
    (Set.mem_range.mpr ⟨⟨π,Finset.mem_singleton_self _⟩, rfl⟩)
  have hπ' := (chart {π} s).algebraMap_mem π
  rintro (_|_|m)
  · rw [pow_zero, mul_one]
    exact pow_mem hπ' _
  · rw [pow_one]
    change i π^(d+2) * z ∈ _
    have he : i π ^ (d+2) * z = (divBy π s)^(d+2) * i w := by
      apply (IsLocalization.Away.algebraMap_pow_isUnit (S := Localization.Away s)
        s (d+2)).mul_right_cancel
      rw [mul_assoc, hz, mul_right_comm _ (i w), ← mul_pow, divBy_mul_algebraMap]
    rw [he]
    exact mul_mem (pow_mem hπ _) ((chart {π} s).algebraMap_mem _)
  · have hz0 : z*z = 0 := by
      unfold z
      rw [mul_mul_mul_comm, ← map_mul, hw, map_zero, zero_mul]
    rw [pow_succ z, pow_succ z, mul_assoc (z ^ m), hz0, mul_zero, mul_zero]
    exact zero_mem _

end ScottishNine
