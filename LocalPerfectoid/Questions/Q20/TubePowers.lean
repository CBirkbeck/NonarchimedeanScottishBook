module
public import LocalPerfectoid.Questions.Q20.TubeUnion

/-! # Regular pairs for fractional powers of the tube equation -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Purity.Tube
open Polynomial Function TauCeti
open scoped nonZeroDivisors

variable {M K : Type} [CommRing M] [CommRing K] [Algebra M K]
    {p : ℕ} [hp : Fact p.Prime] {π : M} (hd : π ^ p ∣ (p : M))
    (hf : Bijective (frobeniusModPow p hd))

lemma regular_base {u : M} {k : ℕ} (h : u ^ k ∈ M⁰) (hk : 0 < k) : u ∈ M⁰ := by
  obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [hl, pow_succ] at h
  exact (mul_mem_nonZeroDivisors.mp h).2

lemma divides_base {u q : M} {k : ℕ} (hr : u ^ k ∈ M⁰) (hk : 0 < k)
    (h : ∀ a, u ^ k ∣ q ^ k * a → u ^ k ∣ a) :
    ∀ a, u ∣ q * a → u ∣ a := by
  have hu := regular_base hr hk
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  intro a ha
  apply (dvd_cancel_left_mem_nonZeroDivisors (pow_mem hu l)).mp
  rw [← pow_succ]
  apply h
  rw [pow_succ, pow_succ, mul_left_comm (q ^ l * q), mul_assoc (q ^ l)]
  exact mul_dvd_mul (dvd_refl _) (dvd_mul_of_dvd_right ha _)

lemma divides_pow {u q : M} (hr : u ∈ M⁰) (h : ∀ a, u ∣ q * a → u ∣ a)
    (k : ℕ) : ∀ a, u ^ k ∣ q * a → u ^ k ∣ a := by
  induction k with
  | zero => simp
  | succ k ih =>
    intro a ha
    rw [pow_succ'] at ha ⊢
    obtain ⟨b, rfl⟩ := h a (dvd_trans (dvd_mul_right _ _) ha)
    rw [mul_left_comm, dvd_cancel_left_mem_nonZeroDivisors hr] at ha
    exact mul_dvd_mul (dvd_refl _) (ih _ ha)

omit hp in
lemma tower_pow {q : ℕ → M} (hq : ∀ n, q (n + 1) ^ p = q n) (i : ℕ) :
    q i ^ (p ^ i) = q 0 := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ', pow_mul, hq, ih]

include hp in
theorem pair {u q : ℕ → M} (hu : ∀ n, u (n + 1) ^ p = u n) (hq : ∀ n, q (n + 1) ^ p = q n)
    (hr : u 0 ∈ M⁰) (h : ∀ a, u 0 ∣ q 0 * a → u 0 ∣ a) (j i : ℕ) :
    u i ^ j ∈ M⁰ ∧ ∀ a, u i ^ j ∣ q i * a → u i ^ j ∣ a := by
  rw [← tower_pow hu i, ← tower_pow hq i] at h
  rw [← tower_pow hu i] at hr
  have hk := pow_pos hp.out.pos i
  have hv := regular_base hr hk
  exact ⟨pow_mem hv j, divides_pow hv (divides_base hr hk h) j⟩

end ScottishTwenty.Purity.Tube
end
