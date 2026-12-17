module
public import LocalPerfectoid.Questions.Q20.TwentyAlgebra
import Mathlib.Tactic.Ring

/-! # Division at a vanishing parameter in a seminormal ring

No cancellation of a zero divisor is required. We descend the powers of
the prospective quotient while keeping its annihilator condition.
-/

@[expose] public section
namespace ScottishTwenty.SwanSeminormal

variable {B : Type} [CommRing B] [IsReduced B] {a b c : B} {d n : ℕ}

/-- The quotient vanishes on components on which the denominator vanishes. -/
def Supported (b x : B) := ∀ z, b * z = 0 → x * z = 0

omit [IsReduced B] in
lemma Supported.pow {x : B} (h : Supported b x) (hn : 0 < n) : Supported b (x ^ n) := by
  intro z hz
  obtain ⟨w, hw⟩ := dvd_pow_self x hn.ne'
  rw [hw, mul_comm x, mul_assoc, h z hz, mul_zero]

lemma Supported.cancel {x y : B} (hx : Supported b x) (hy : Supported b y)
    (he : b ^ n * x = b ^ n * y) : x = y := by
  have hz : b * (x - y) = 0 := by
    apply IsReduced.eq_zero
    refine ⟨n + 1, ?_⟩
    rw [mul_pow, pow_succ, pow_succ', show b ^ n * b * ((x - y) * (x - y) ^ n) =
      (b ^ n * (x - y)) * (b * (x - y) ^ n) by ring, mul_sub, he, sub_self, zero_mul]
  apply sub_eq_zero.mp
  exact IsReduced.eq_zero _ ⟨2, by rw [sq, sub_mul, hx _ hz, hy _ hz, sub_self]⟩

private theorem descend (hs : SwanSeminormal B) (n : ℕ)
    (h : ∀ m ≥ n, 0 < m → ∃ x, b ^ m * x = a ^ m ∧ Supported b x) :
    ∃ x, b * x = a ∧ Supported b x := by
  induction n with
  | zero => simpa using h 1 (by decide) (by decide)
  | succ n ih =>
    apply ih
    intro m hm hpos
    obtain ⟨x, hx, hx'⟩ := h (m * 2) (by omega) (by omega)
    obtain ⟨y, hy, hy'⟩ := h (m * 3) (by omega) (by omega)
    have he : x ^ 3 = y ^ 2 := by
      apply (hx'.pow (by decide : 0 < 3)).cancel (hy'.pow (by decide : 0 < 2)) (n := m * 2 * 3)
      rw [pow_mul b (m * 2) 3, ← mul_pow, hx, ← pow_mul b, mul_right_comm m 2 3,
        pow_mul b (m * 3) 2, ← mul_pow, hy,
        ← pow_mul, ← pow_mul, mul_right_comm m 3 2]
    obtain ⟨z, hz, hz'⟩ := hs x y he
    refine ⟨z, ?_, ?_⟩
    · have h2 : (b ^ m * z) ^ 2 = (a ^ m) ^ 2 := by rw [mul_pow, hz, ← pow_mul, hx, pow_mul]
      have h3 : (b ^ m * z) ^ 3 = (a ^ m) ^ 3 := by rw [mul_pow, hz', ← pow_mul, hy, pow_mul]
      apply sub_eq_zero.mp
      exact IsReduced.eq_zero _ ⟨3, by
        generalize b ^ m * z = U, a ^ m = V at h2 h3 ⊢
        calc
          (U - V) ^ 3 = 4 * (U ^ 3 - V ^ 3) - 3 * (U + V) * (U ^ 2 - V ^ 2) := by ring
          _ = 0 := by rw [h2, h3]; ring⟩
    · intro t ht
      exact IsReduced.eq_zero _ ⟨2, by rw [mul_pow, hz, sq, ← mul_assoc, hx' t ht, zero_mul]⟩

/-- The exact quotient of a by b, extended by zero at the collision. -/
theorem divide (hs : SwanSeminormal B) (hd : 0 < d) (h : a ^ d = b ^ (d + 1) * c) :
    ∃ x : B, b * x = a ∧ x ^ d = b * c := by
  have hh (m : ℕ) (hm : d * d ≤ m) (_ : 0 < m) :
      ∃ x, b ^ m * x = a ^ m ∧ Supported b x := by
    have he : m + 1 ≤ (d + 1) * (m / d) := by
      have hl := (Nat.le_div_iff_mul_le hd).mpr hm
      have hr := Nat.mod_lt m hd
      rw [add_mul, one_mul]
      have := Nat.mod_add_div m d
      omega
    have hv : b ^ (m + 1) ∣ a ^ m := by
      refine (pow_dvd_pow _ he).trans ?_
      rw [pow_mul]
      exact (pow_dvd_pow_of_dvd (show b ^ (d + 1) ∣ a ^ d from ⟨c, h⟩) _).trans
        (by rw [← pow_mul]; exact pow_dvd_pow _ (Nat.mul_div_le _ _))
    obtain ⟨x, hx⟩ := hv
    refine ⟨b * x, by rw [hx, pow_succ, mul_assoc], fun z hz ↦ ?_⟩
    rw [mul_comm b, mul_assoc, hz, mul_zero]
  obtain ⟨x, hx, hx'⟩ := descend hs _ hh
  refine ⟨x, hx, (hx'.pow hd).cancel (n := d) ?_ ?_⟩
  · intro z hz
    rw [mul_comm b, mul_assoc, hz, mul_zero]
  · rw [← mul_pow, hx, h, pow_succ, mul_assoc]

end ScottishTwenty.SwanSeminormal
end
