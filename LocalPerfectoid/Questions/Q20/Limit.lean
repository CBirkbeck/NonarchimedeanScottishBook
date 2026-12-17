module
public import LocalPerfectoid.Questions.Q20.FixedApproximation
public import TauCeti.RingTheory.Perfectoid.Complete
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Passing to the integral limit with explicit principal quotients

An approximation in S[1/p] gives an ordinary radical element in S as soon
as the integral congruence to x and the Cauchy bound on the principal
quotients are retained. The ideal (f) need not be closed or p-saturated.
-/

@[expose] public section
namespace ScottishTwenty.Collision

variable {p k d e : ℕ} [hp : Fact p.Prime] {S : Type*} [CommRing S] {x z h : S}

/-- A power of p lost in clearing the principal relation is harmless.
The congruence exponent is unchanged. -/
theorem clear_loss (hh : (p : S) ∣ (h - x) ^ (p ^ k))
    (hd : x ^ p + p * z ∣ (p : S) ^ e * h ^ d) :
    x ^ p + p * z ∣ h ^ (p ^ (k + 1) * e + d) := by
  let f := x ^ p + p * z
  have h₁ := ((hp.out.dvd_sub_pow_iff_dvd_pow_sub_pow (Commute.all h x) k).mp hh).trans
    (sub_dvd_pow_sub_pow _ _ p)
  rw [← pow_mul, ← pow_mul, ← pow_succ] at h₁
  have h₂ := (show (p : S) ∣ f - x ^ p from ⟨z, by unfold f; ring1⟩).trans
    (sub_dvd_pow_sub_pow _ _ (p ^ k))
  rw [← pow_mul, mul_comm p (p ^ k), ← pow_succ] at h₂
  have h₃ : (p : S) ∣ h ^ (p ^ (k + 1)) - f ^ (p ^ k) := by
    simpa only [sub_sub_sub_cancel_right] using dvd_sub h₁ h₂
  obtain ⟨b, hb⟩ := h₃
  have h₄ : f ∣ h ^ (p ^ (k + 1)) - (p : S) * b := by
    rw [← hb, sub_sub_cancel]
    exact dvd_pow_self _ (pow_ne_zero _ hp.out.ne_zero)
  have h₅ := dvd_mul_of_dvd_left (h₄.trans (sub_dvd_pow_sub_pow _ _ e)) (h ^ d)
  rw [pow_add, pow_mul]
  convert dvd_add h₅ (dvd_mul_of_dvd_left hd (b ^ e)) using 1
  rw [mul_pow]
  ring1

omit hp
variable {R : Type*} [CommRing R] (φ : S →+* R)

def Small (φ : S →+* R) (p n : ℕ) (a : R) : Prop :=
  ∃ b : S, a = φ ((p : S) ^ n * b)

variable {φ} {a b : R} {m n : ℕ}

theorem Small.sub (ha : Small φ p n a) (hb : Small φ p n b) : Small φ p n (a - b) := by
  obtain ⟨a, rfl⟩ := ha
  obtain ⟨b, rfl⟩ := hb
  exact ⟨a - b, by rw [mul_sub, map_sub]⟩

theorem Small.add (ha : Small φ p n a) (hb : Small φ p n b) : Small φ p n (a + b) := by
  obtain ⟨a, rfl⟩ := ha
  obtain ⟨b, rfl⟩ := hb
  exact ⟨a + b, by rw [mul_add, map_add]⟩

theorem Small.mul (ha : Small φ p n a) (hb : Small φ p m b) : Small φ p (n + m) (a * b) := by
  obtain ⟨a, rfl⟩ := ha
  obtain ⟨b, rfl⟩ := hb
  exact ⟨a * b, by rw [← map_mul, pow_add]; congr 1; ring1⟩

theorem Small.down (ha : Small φ p n a) (hm : m ≤ n) : Small φ p m a := by
  obtain ⟨a, rfl⟩ := ha
  obtain ⟨b, hb⟩ := pow_dvd_pow (p : S) hm
  exact ⟨b * a, by rw [hb, mul_assoc]⟩

theorem small_map (x : S) : Small φ p 0 (φ x) := ⟨x, by rw [pow_zero, one_mul]⟩

theorem Small.pow_sub (ha : Small φ p n (a - φ x)) (d : ℕ) :
    Small φ p n (a ^ d - φ (x ^ d)) := by
  obtain ⟨y, hy⟩ := ha
  have he : a = φ ((p : S) ^ n * y + x) := by rw [map_add, ← hy, sub_add_cancel]
  have h : (p : S) ^ n ∣ ((p : S) ^ n * y + x) ^ d - x ^ d := by
    apply dvd_trans _ (sub_dvd_pow_sub_pow _ _ _)
    rw [add_sub_cancel_right]
    exact dvd_mul_right _ _
  obtain ⟨z, hz⟩ := h
  exact ⟨z, by rw [he, ← map_pow, ← map_sub, hz]⟩

variable [IsAdicComplete (Ideal.span {(p : S)}) S]

/-- Lift the increments, then sum upstairs. No injectivity or saturation
hypothesis on the presentation of the lattice is used. -/
theorem lift_limit (a : ℕ → R) (ha : a 0 = φ x)
    (hc : ∀ n, Small φ p (n + 1) (a (n + 1) - a n)) :
    ∃ y : S, (p : S) ∣ y - x ∧ ∀ n, Small φ p (n + 1) (a n - φ y) := by
  choose b hb using hc
  let c : ℕ → S := fun i ↦ (p : S) * b i
  obtain ⟨L, hL⟩ := IsAdicComplete.exists_smodEq_sum_range
    (Ideal.mem_span_singleton_self (p : S)) c
  have ht (n : ℕ) : a n = φ ((∑ i ∈ Finset.range n, (p : S) ^ i * c i) + x) := by
    induction n with
    | zero => simpa using ha
    | succ n ih =>
      rw [Finset.sum_range_succ, add_right_comm, map_add, ← ih, ← sub_add_cancel (a (n + 1)) (a n),
        hb, pow_succ, mul_assoc, add_comm]
  have hl (n : ℕ) : (p : S) ^ (n + 1) ∣ (∑ i ∈ Finset.range n, (p : S) ^ i * c i) - L := by
    have hh := hL (n + 1)
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton, Finset.sum_range_succ] at hh
    have hu : (p : S) ^ (n + 1) ∣ (p : S) ^ n • c n :=
      ⟨b n, by rw [smul_eq_mul, pow_succ, mul_assoc]⟩
    rw [add_sub_right_comm] at hh
    simpa only [add_sub_cancel_right, smul_eq_mul] using dvd_sub hh hu
  refine ⟨L + x, ?_, fun n ↦ ?_⟩
  · rw [add_sub_cancel_right]
    simpa using hl 0
  · obtain ⟨y, hy⟩ := hl n
    exact ⟨y, by rw [ht, ← map_sub, add_sub_add_right_eq_sub, hy]⟩

/-- Loss of at most one factor of p when detecting vanishing after lifting
an equation back through the map to S[1/p]. -/
theorem kill_small (hker : ∀ a : S, φ a = 0 → (p : S) * a = 0)
    (ha : ∀ n, Small φ p n (φ x)) : (p : S) * x = 0 := by
  apply (IsHausdorff.eq_iff_smodEq (I := Ideal.span {(p : S)})).mpr
  intro n
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton, sub_zero]
  obtain ⟨y, hy⟩ := ha n
  have he := hker (x - (p : S) ^ n * y) (by rw [map_sub, hy, sub_self])
  rw [mul_sub, sub_eq_zero] at he
  exact ⟨(p : S) * y, he.trans (mul_left_comm _ _ _)⟩

include hp in
/-- Simultaneously lift a sequence and the principal quotients of its
powers. Here b is the quotient after clearing a fixed denominator p^e.
No quotient division or closedness of the principal ideal is used. -/
theorem radical_limit (x z : S) (a b : ℕ → R)
    (hker : ∀ y : S, φ y = 0 → (p : S) * y = 0)
    (ha : ∃ u : S, a 0 = φ u ∧ (p : S) ∣ (u - x) ^ (p ^ k))
    (hb : Small φ p 0 (b 0))
    (hc : ∀ n, Small φ p (n + 1) (a (n + 1) - a n))
    (hc' : ∀ n, Small φ p (n + 1) (b (n + 1) - b n))
    (hd : ∀ n, Small φ p n ((p : R) ^ e * (a n) ^ d - φ (x ^ p + p * z) * b n)) :
    ∃ h : S, x ^ p + p * z ∣ h ^ (p ^ (k + 1) * (e + 1) + d) ∧ (p : S) ∣ (h - x) ^ (p ^ k) := by
  obtain ⟨u, hu, hu'⟩ := ha
  obtain ⟨v, hv⟩ := hb
  rw [pow_zero, one_mul] at hv
  obtain ⟨h, hh, ha⟩ := lift_limit a hu hc
  obtain ⟨q, _, hb⟩ := lift_limit b hv hc'
  have he : (p : S) ∣ (h - x) ^ (p ^ k) := by
    have hx : (p : S) ∣ (h - x) - (u - x) := by simpa using hh
    simpa using dvd_add (hx.trans (sub_dvd_pow_sub_pow _ _ (p ^ k))) hu'
  refine ⟨h, clear_loss he ?_, he⟩
  let f := x ^ p + p * z
  have hev : (p : S) * ((p : S) ^ e * h ^ d - f * q) = 0 := by
    apply kill_small hker
    intro n
    have h₁ := ((ha n).pow_sub d).down (Nat.le_succ n)
    have h₂ := (hb n).down (Nat.le_succ n)
    have h₃ := (small_map (φ := φ) ((p : S) ^ e)).mul h₁
    have h₄ := (small_map (φ := φ) f).mul h₂
    rw [zero_add] at h₃ h₄
    convert (hd n).sub (h₃.sub h₄) using 1
    simp only [map_sub, map_mul, map_pow, map_natCast, f, map_add]
    ring1
  refine ⟨(p : S) * q, ?_⟩
  change _ = f * _
  rw [pow_succ']
  linear_combination hev

variable [Algebra S R] [IsReduced S] [IsLocalization.Away (p : S) R]

omit [IsAdicComplete (Ideal.span {(p : S)}) S] in
theorem away_kernel (y : S) (hy : algebraMap S R y = 0) : (p : S) * y = 0 := by
  rw [← map_zero (algebraMap S R), IsLocalization.eq_iff_exists (Submonoid.powers (p : S))] at hy
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := hy
  change (p : S) ^ n * y = _ at hn
  rw [mul_zero] at hn
  apply IsReduced.eq_zero
  refine ⟨n + 1, ?_⟩
  rw [mul_pow, pow_succ', pow_succ, show (p : S) * (p : S) ^ n * (y ^ n * y) = ((p : S) ^ n * y) *
    ((p : S) * y ^ n) by ring,
    hn, zero_mul]

end ScottishTwenty.Collision
end
