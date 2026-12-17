module
public import LocalPerfectoid.Questions.Q20.ScalarContent

/-! # Strict rational orders of divisibility -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Content

variable {S : Type} [CommRing S]

/-- A witness of divisibility by a strictly larger rational order than `a/b`.
This definition uses no regularity assumption on the divisor. -/
def OrderCut (d : S) (a b : ℕ) (x : S) : Prop :=
  ∃ k : ℕ, 0 < k ∧ d ^ (a * k + 1) ∣ x ^ (b * k)

variable {d x y : S} {a b : ℕ}

private lemma enlarge {k n : ℕ} (h : d ^ (a * k + 1) ∣ x ^ (b * k)) (hn : 0 < n) :
    d ^ (a * (k * n) + 1) ∣ x ^ (b * (k * n)) := by
  rw [← mul_assoc b, pow_mul]
  apply dvd_trans _ (pow_dvd_pow_of_dvd h n)
  rw [← pow_mul, add_mul, one_mul, mul_assoc]
  exact pow_dvd_pow _ (Nat.add_le_add_left hn _)

private lemma blocks {M L : ℕ} (h : d ^ M ∣ x ^ L) (i : ℕ) :
    d ^ (M * (i / L)) ∣ x ^ i := by
  rw [pow_mul]
  apply (pow_dvd_pow_of_dvd h (i / L)).trans
  rw [← pow_mul, mul_comm]
  exact pow_dvd_pow _ (Nat.div_mul_le_self _ _)

/-- Pass to a common witness. A binomial term loses at most one whole block,
so the excess divisibility from the other blocks suffices. -/
lemma OrderCut.add (hb : 0 < b) (hx : OrderCut d a b x) (hy : OrderCut d a b y) :
    OrderCut d a b (x + y) := by
  obtain ⟨m, hm, hx⟩ := hx
  obtain ⟨n, hn, hy⟩ := hy
  let k := m * n
  have hk : 0 < k := Nat.mul_pos hm hn
  have hx' : d ^ (a * k + 1) ∣ x ^ (b * k) := enlarge hx hn
  have hy' : d ^ (a * k + 1) ∣ y ^ (b * k) := by
    unfold k
    rw [mul_comm m n]
    exact enlarge hy hm
  let t := a * k + 2
  let N := b * k * t
  refine ⟨k * t, Nat.mul_pos hk (by unfold t; omega), ?_⟩
  rw [← mul_assoc a, ← mul_assoc b, add_pow]
  apply Finset.dvd_sum
  intro i hi
  apply dvd_mul_of_dvd_left
  apply dvd_trans _ (mul_dvd_mul (blocks hx' i) (blocks hy' (N - i)))
  rw [← pow_add, ← mul_add]
  apply pow_dvd_pow
  have hi' : i ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have ht := Nat.add_div_le_div_add_div_add_one i (N - i) (b * k)
  rw [Nat.add_sub_of_le hi', show N = b * k * t from rfl,
    Nat.mul_div_cancel_left _ (Nat.mul_pos hb hk)] at ht
  have ht' : a * k + 1 ≤ i / (b * k) + (N - i) / (b * k) := by
    change a * k + 2 ≤ i / (b * k) + (N - i) / (b * k) + 1 at ht
    omega
  apply le_trans _ (Nat.mul_le_mul_left _ ht')
  unfold t
  exact le_of_eq (by ring)

end ScottishTwenty.Content
end
