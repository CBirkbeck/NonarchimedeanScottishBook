module
public import LocalPerfectoid.Questions.Q20.ContentAdvance
public import LocalPerfectoid.Questions.Q20.ContentDivide
public import LocalPerfectoid.Questions.Q20.ContentCancel

/-! # Integral approximants to a scalar coefficient -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Content
open TauCeti.Perfectoid Kummer

variable {p : ℕ} [hp : Fact p.Prime] {S : Type} [CommRing S] [IsIntegralPerfectoid p S]
    {r M : ℕ} {d z : S} (D : Data p S)

/-- The divisibility used at every step of the expansion. -/
def DividesAt (d z : S) (r : ℕ) :=
  ∀ {M : ℕ} {x y : S}, 0 < M → OrderCut d (r * M) ((r + 1) * M) x →
    x ^ r ∣ y ^ (r + 1) → d ∣ y * z

variable (H : DividesAt d z r)

include H in
lemma expansion (hr' : 0 < r) (α : S) (hα : α ^ (r + 1) ∣ (p : S))
    (e k : ℕ) (hk : 0 < k) (hL : r + 1 ∣ p ^ k) (hM : (r + 1) * M ≤ p ^ k)
    (i : ℕ) (hi : i < M) :
    ∃ Y R : S, (D.t e) ^ i * d * z = d * Y + R * z ∧
      OrderCut d 1 (2 * (r + 1)) Y ∧
      OrderCut d ((r + 1) * M - 1 - i) ((r + 1) * M) R ∧ (α ^ i) ^ (r + 1) ∣ R := by
  have hM' : 0 < M := by omega
  have hb : 0 < (r + 1) * M := by positivity
  induction i with
  | zero =>
    refine ⟨0, d, by ring, OrderCut.zero _ _ _ (by positivity), ⟨1, by decide, ?_⟩, by simp⟩
    rw [Nat.sub_zero, mul_one, mul_one, Nat.sub_add_cancel hb]
  | succ i ih =>
    obtain ⟨Y, R, hY, hY', hR, hα'⟩ := ih (by omega)
    let a := (r + 1) * M - 1 - (i + 1)
    have hle : r * M ≤ a := by unfold a; rw [add_mul, one_mul]; omega
    rw [show (r + 1) * M - 1 - i = a + 1 by unfold a; rw [add_mul, one_mul]; omega] at hR
    obtain ⟨y, w, hz, hy, hz', hd⟩ := advance D e k hk hb
      (show a ≤ p ^ k by unfold a; omega) hL hα hR hα'
    have hu := hy.relax hle
    obtain ⟨c, hc⟩ := H hM' hu
      (y := y ^ r) (by rw [pow_right_comm])
    refine ⟨D.t e * Y + y * c, w, ?_, ?_, hz', by rw [pow_succ α i]; exact hd⟩
    · rw [pow_succ']
      calc
        _ = D.t e * ((D.t e) ^ i * d * z) := by ring
        _ = D.t e * (d * Y) + (D.t e * R) * z := by rw [hY]; ring
        _ = D.t e * (d * Y) + y * (y ^ r * z) + w * z := by rw [hz, pow_succ']; ring
        _ = _ := by rw [hc]; ring
    apply OrderCut.add (by positivity) (hY'.factor (dvd_mul_left _ _))
    apply OrderCut.factor _ (dvd_mul_right _ _)
    exact hu.small_part hb (by nlinarith [Nat.mul_le_mul_right M hr'])

end ScottishTwenty.Content
end
