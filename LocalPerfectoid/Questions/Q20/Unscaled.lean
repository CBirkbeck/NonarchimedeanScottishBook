module

public import LocalPerfectoid.Questions.Q20.SharpRemove

/-! # Unscaled principal approximation of arbitrary depth -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Fourier.Deep
open TauCeti.Perfectoid Kummer

variable {p : ℕ} [hp : Fact p.Prime] {S : Type*} [CommRing S]
    [IsIntegralPerfectoid p S] (D : Data p S)

/-- Remove the small scalar by matching an ordinary approximate root
first. This controls the components on which p vanishes. -/
lemma match_root (f H : S) (k e : ℕ) (he : 1 ≤ e)
    (ha : (p : S) ∣ H ^ (p ^ k) - D.t e * f) :
    ∃ x : S, H = D.t (e + k) * x ∧ D.t 1 ∣ x ^ (p ^ k) - f := by
  obtain ⟨a, z, hz⟩ := approx_pow D f k
  have h₀ : (p : S) ∣ a ^ (p ^ k) - f := by
    rw [← hz, sub_add_cancel_left]
    exact dvd_neg.mpr (dvd_mul_right _ _)
  have h₁ : D.t k ∣ H - D.t (e + k) * a := by
    rw [t_detect, hp.out.dvd_sub_pow_iff_dvd_pow_sub_pow (Commute.all _ _) k, mul_pow, shift_pow]
    convert dvd_sub ha (dvd_mul_of_dvd_right h₀ (D.t e)) using 1
    ring
  have h₂ : D.t (e + k) * D.t (k + 1) ∣ D.t k := by
    apply (mul_dvd_mul (t_mono D (show k + 1 ≤ e + k by omega)) (dvd_refl _)).trans
    rw [← sq]
    exact (pow_dvd_pow _ hp.out.two_le).trans (dvd_of_eq (D.roots k))
  obtain ⟨b, hb⟩ := h₂.trans h₁
  let x := a + D.t (k + 1) * b
  refine ⟨x, by unfold x; linear_combination hb, ?_⟩
  have hw : D.t 1 ∣ (x - a) ^ (p ^ k) := by
    unfold x
    rw [add_sub_cancel_left, mul_pow, Nat.add_comm k 1, shift_pow]
    exact dvd_mul_right _ _
  have ht : D.t 1 ∣ (p : S) := (dvd_pow_self _ (pow_ne_zero _ hp.out.ne_zero)).trans (D.t_dvd 1)
  let I := Ideal.span {D.t 1}
  let g := Ideal.Quotient.mk I
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change g _ = 0
  cases subsingleton_or_nontrivial (S ⧸ I) with
  | inl h => exact h.elim _ _
  | inr h =>
    have : CharP (S ⧸ I) p := (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
      rw [← map_natCast g]; exact Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mem_span_singleton.mpr ht))
    have h' : g ((x - a) ^ (p ^ k)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hw)
    rw [map_pow, map_sub, sub_pow_char_pow] at h'
    rw [map_sub, map_pow, sub_eq_zero.mp h', ← map_pow, sub_eq_zero]
    exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (ht.trans h₀))

lemma unscaled_aux (f : S) (k : ℕ) (hk : 0 < k) :
    ∃ x : S, f ∣ x ^ (p ^ k + 2) ∧ D.t 1 ∣ x ^ (p ^ k) - f := by
  have : IsReduced S := IsIntegralPerfectoid.isReduced p
  let e := k + 3
  obtain ⟨H, hH, ha⟩ := sharp D f e k hk
  obtain ⟨x, hx, hc⟩ := match_root D f H k e (by unfold e; omega) ha
  let v := D.t e ^ 2
  have hd : f ∣ v * x ^ (p ^ k + 1) := by
    rw [hx, mul_pow, pow_succ (D.t _), shift_pow] at hH
    exact hH.trans (mul_dvd_mul (by
      unfold v; rw [sq]; exact mul_dvd_mul (dvd_refl _) (t_mono D (Nat.le_add_right _ _)))
        (dvd_refl _))
  refine ⟨x, remove_loss (pow_pos hp.out.pos _) hc hd ?_, hc⟩
  intro b hb
  have hp' : (p : S) ∣ b ^ (p ^ (k + 1)) := by
    rw [pow_succ, pow_mul]
    exact (D.dvd_t 1).trans (by simpa only [pow_one] using pow_dvd_pow_of_dvd hb p)
  apply Dvd.dvd.trans _ ((t_detect D (k + 1) b).mpr hp')
  unfold v
  rw [← pow_mul]
  have h4 : 2 * 2 ≤ p ^ 2 := by nlinarith [hp.out.two_le]
  exact (pow_dvd_pow _ h4).trans (dvd_of_eq (shift_pow D (k + 1) 2))

/-- Every q-th root modulo the first parameter can be chosen so that
its next power is divisible by the radicand. No scaling or regularity
of p is required. -/
theorem unscaled (f : S) (k : ℕ) :
    ∃ h : S, f ∣ h ^ (p ^ k + 1) ∧ D.t 1 ∣ h ^ (p ^ k) - f := by
  obtain ⟨x, hx, hc⟩ := unscaled_aux D f (k + 1) (Nat.succ_pos _)
  refine ⟨x ^ p, ?_, by rw [← pow_mul, ← pow_succ']; exact hc⟩
  rw [← pow_mul, mul_add, mul_one, ← pow_succ']
  exact hx.trans (pow_dvd_pow _ (Nat.add_le_add_left hp.out.two_le _))

end ScottishTwenty.Fourier.Deep
end
