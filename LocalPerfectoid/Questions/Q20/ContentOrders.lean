module
public import LocalPerfectoid.Questions.Q20.ContentOrder

/-! # Divisibility through a sharp approximate root -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Content

variable {S : Type} [CommRing S] {d x y : S} {a b c L n q : ℕ}

lemma OrderCut.factor (h : OrderCut d a b x) (hy : x ∣ y) : OrderCut d a b y := by
  obtain ⟨m, hm, h⟩ := h
  exact ⟨m, hm, h.trans (pow_dvd_pow_of_dvd hy _)⟩

lemma OrderCut.relax (h : OrderCut d a b x) (hle : c ≤ a) : OrderCut d c b x := by
  obtain ⟨m, hm, h⟩ := h
  exact ⟨m, hm, (pow_dvd_pow _ (Nat.add_le_add_right (Nat.mul_le_mul_right m hle) 1)).trans h⟩

/-- Passing through a sharp approximate root costs one numerator unit. -/
lemma OrderCut.lower (h : OrderCut d (a + 1) b x) (ha : a ≤ q)
    (hy : x ^ q ∣ y ^ (q + 1)) (hq : 0 < q) : OrderCut d a b y := by
  obtain ⟨m, hm, h⟩ := h
  refine ⟨m * (q + 1), by positivity, ?_⟩
  have he : a * (m * (q + 1)) + 1 ≤ ((a + 1) * m + 1) * q := by
    nlinarith [Nat.mul_le_mul_left m ha]
  apply (pow_dvd_pow _ he).trans
  rw [pow_mul, ← mul_assoc, mul_comm (b * m), pow_mul y]
  apply (pow_dvd_pow_of_dvd h q).trans
  rw [← pow_mul, mul_comm (b * m), pow_mul]
  exact pow_dvd_pow_of_dvd hy _

lemma OrderCut.small_part (h : OrderCut d a b (y ^ L)) (hb : 0 < b) (ha : b ≤ 2 * a) :
    OrderCut d 1 (2 * L) y := by
  obtain ⟨m, hm, h⟩ := h
  refine ⟨b * m, by positivity, ?_⟩
  have he : 1 * (b * m) + 1 ≤ (a * m + 1) * 2 := by nlinarith [Nat.mul_le_mul_right m ha]
  apply (pow_dvd_pow _ he).trans
  rw [pow_mul]
  apply (pow_dvd_pow_of_dvd h 2).trans
  rw [← pow_mul, ← pow_mul, show L * (b * m * 2) = 2 * L * (b * m) by ring]

lemma OrderCut.zero (d : S) (a b : ℕ) (hb : 0 < b) : OrderCut d a b 0 :=
  ⟨1, by decide, by rw [mul_one b, zero_pow hb.ne']; exact dvd_zero _⟩

end ScottishTwenty.Content
end
