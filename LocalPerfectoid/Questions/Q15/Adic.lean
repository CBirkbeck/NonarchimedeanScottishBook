module
public import LocalPerfectoid.Questions.Q15.Regular
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.Algebra.CharP.Lemmas

/-! # Adic products and closed divisibility -/

@[expose] public section
namespace ScottishFifteen

variable {A : Type} [CommRing A]

/-- The new factor in the normalized product is invisible to increasing precision. -/
theorem deepen {p : ℕ} [hp : Fact p.Prime] {x y : A} (h : (p : A) ∣ x - y) (i : ℕ) :
    (p : A) ^ (i + 1) ∣ x ^ (p ^ i) - y ^ (p ^ i) := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    let a := x ^ (p ^ i)
    let b := y ^ (p ^ i)
    have hh : (p : A) ^ (i + 1 + 1) ∣ (a - b) ^ p := by
      apply dvd_trans _ (pow_dvd_pow_of_dvd ih p)
      rw [← pow_mul]
      exact pow_dvd_pow _ (by nlinarith [hp.out.two_le])
    have he : (p : A) ^ (i + 1 + 1) ∣ p * (a - b) := by
      rw [pow_succ']
      exact mul_dvd_mul_left _ ih
    have hd := hp.out.dvd_add_pow_sub_pow_of_dvd (a - b) b hh he
    rw [sub_add_cancel] at hd
    rwa [pow_succ p i, pow_mul, pow_mul]

variable (π : A) [IsAdicComplete (Ideal.span {π}) A]

theorem adic_limit (x : ℕ → A) (h : ∀ n, π ^ n ∣ x (n + 1) - x n) :
    ∃ a : A, ∀ n, π ^ n ∣ a - x n := by
  have hc {m n : ℕ} (hmn : m ≤ n) : π ^ m ∣ x n - x m := by
    induction n, hmn using Nat.le_induction with
    | base => rw [sub_self]; exact dvd_zero _
    | succ n hmn ih =>
      simpa only [sub_add_sub_cancel] using
        dvd_add ((pow_dvd_pow π hmn).trans (h n)) ih
  obtain ⟨a, ha⟩ := IsPrecomplete.prec (I := Ideal.span {π}) (f := x) inferInstance
    (fun {m n} hmn ↦ by
      apply SModEq.symm
      rw [SModEq.sub_mem, Ideal.span_singleton_pow, Ideal.smul_eq_mul, Ideal.mul_top]
      exact Ideal.mem_span_singleton.mpr (hc hmn))
  refine ⟨a, fun n ↦ ?_⟩
  have hh := (ha n).symm
  rwa [SModEq.sub_mem, Ideal.span_singleton_pow, Ideal.smul_eq_mul, Ideal.mul_top,
    Ideal.mem_span_singleton] at hh

theorem closed_dvd [IsDomain A] (hp : π ≠ 0) {x a : A} (hr : Regular π a)
    (h : ∀ n : ℕ, ∃ y, π ^ n ∣ x - a * y) : a ∣ x := by
  choose u hu using h
  obtain ⟨b, hb⟩ := adic_limit π u (fun n ↦ by
    apply hr.pow_left hp n
    rw [mul_sub]
    simpa only [sub_sub_sub_cancel_left] using
      dvd_sub (hu n) ((pow_dvd_pow π (Nat.le_succ n)).trans (hu (n + 1))))
  refine ⟨b, sub_eq_zero.mp (IsHausdorff.haus (I := Ideal.span {π}) inferInstance (x - a * b) ?_)⟩
  intro n
  rw [SModEq.sub_mem, sub_zero, Ideal.span_singleton_pow, Ideal.smul_eq_mul, Ideal.mul_top,
    Ideal.mem_span_singleton]
  have h' := dvd_mul_of_dvd_right (hb n) a
  rw [mul_sub] at h'
  simpa only [sub_sub_sub_cancel_right] using dvd_sub (hu n) h'

theorem unit_adjust (x : A) : IsUnit (π * x + 1) :=
  Ring.mem_jacobson_iff.mp (IsAdicComplete.le_jacobson (Ideal.span {π})
    (Ideal.mem_span_singleton_self π)) x

end ScottishFifteen
