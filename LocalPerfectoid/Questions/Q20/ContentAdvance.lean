module
public import LocalPerfectoid.Questions.Q20.ContentOrders

/-! # Expanding a scalar at successively finer precision -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Content
open TauCeti.Perfectoid Kummer

variable {p : ℕ} [hp : Fact p.Prime] {S : Type} [CommRing S] [IsIntegralPerfectoid p S]
    (D : Data p S) {a b L : ℕ} {d x δ α : S}

lemma advance (e k : ℕ) (hk : 0 < k) (hb : 0 < b) (ha : a ≤ p ^ k)
    (hL : L ∣ p ^ k) (hα : α ^ L ∣ (p : S))
    (hx : OrderCut d (a + 1) b x) (hδ : δ ^ L ∣ x) :
    ∃ y z : S, D.t e * x = y ^ L + z ∧
      OrderCut d a b (y ^ L) ∧ OrderCut d a b z ∧ (δ * α) ^ L ∣ z := by
  obtain ⟨f, rfl⟩ := hδ
  obtain ⟨h, hu, hh⟩ := Fourier.Deep.sharp D f e k hk
  obtain ⟨Q, hQ⟩ := hL
  let y := δ * h ^ Q
  have he : y ^ L = δ ^ L * h ^ (p ^ k) := by
    unfold y
    rw [mul_pow, ← pow_mul, mul_comm Q, hQ]
  have hy : OrderCut d a b (y ^ L) := by
    apply hx.lower ha _ (pow_pos hp.out.pos k)
    rw [he, mul_pow, mul_pow]
    apply mul_dvd_mul (pow_dvd_pow _ (Nat.le_succ _))
    rw [pow_right_comm h]
    exact pow_dvd_pow_of_dvd hu _
  refine ⟨y, D.t e * (δ ^ L * f) - y ^ L, by ring, hy, ?_, ?_⟩
  · rw [sub_eq_add_neg]
    exact OrderCut.add hb ((hx.relax (Nat.le_succ a)).factor (dvd_mul_left _ _))
      (hy.factor (dvd_neg.mpr (dvd_refl _)))
  rw [he, mul_left_comm, ← mul_sub, mul_pow]
  exact mul_dvd_mul (dvd_refl _) (hα.trans (dvd_sub_comm.mp hh))

end ScottishTwenty.Content
end
