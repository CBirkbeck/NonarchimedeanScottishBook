module
public import LocalPerfectoid.Questions.Q20.Limit
public import LocalPerfectoid.Questions.Q20.Kummer
public import TauCeti.RingTheory.Perfectoid.Integral.Reduced
import Mathlib.Tactic.Ring
import TauCeti.Algebra.CharP.Lemmas

/-! # Almost integral closure and the limit argument for integral perfectoid rings -/

@[expose] public section
namespace ScottishTwenty.Kummer.Data

open TauCeti TauCeti.Perfectoid ScottishTwenty.Collision

variable {S R : Type*} [CommRing S] [CommRing R] [Algebra S R]
  {p : ℕ} [hp : Fact p.Prime] [IsLocalization.Away (p : S) R]
  [IsIntegralPerfectoid p S] (D : Data p S) {x y : R}

local notation "φ" => algebraMap S R

omit [IsIntegralPerfectoid p S] hp in
theorem root_compat (n : ℕ) : D.t n ^ (p ^ n) = D.t 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_mul, D.roots, ih]

omit [IsIntegralPerfectoid p S] hp in
theorem t_dvd (n : ℕ) : (D.t n) ^ (p ^ n) ∣ (p : S) :=
  ⟨D.e.val, by rw [D.root_compat, D.base, mul_comm]⟩

omit [IsIntegralPerfectoid p S] hp in
theorem dvd_t (n : ℕ) : (p : S) ∣ (D.t n) ^ (p ^ n) :=
  ⟨(D.e⁻¹).val, by rw [D.root_compat, D.base, mul_right_comm, D.e.mul_inv, one_mul]⟩

omit [IsIntegralPerfectoid p S] in
theorem unit_t (n : ℕ) : IsUnit (φ (D.t n)) := by
  apply isUnit_of_dvd_unit _ (IsLocalization.Away.algebraMap_isUnit (S := R) (p : S))
  exact map_dvd φ ((dvd_pow_self _ (pow_ne_zero n hp.out.ne_zero)).trans (D.t_dvd n))

omit [IsIntegralPerfectoid p S] hp in
theorem power_denominator (hx : IsIntegral S x) :
    ∃ m : ℕ, ∀ i : ℕ, ((p : S) ^ m) • x ^ i ∈ (φ).range := by
  obtain ⟨T, hT⟩ := hx.fg_adjoin_singleton
  obtain ⟨⟨_, m, rfl⟩, hm⟩ := IsLocalization.exist_integer_multiples (Submonoid.powers (p : S)) T id
  refine ⟨m, fun i ↦ ?_⟩
  have h : x ^ i ∈ Submodule.span S (T : Set R) := by
    rw [hT]
    exact (Algebra.adjoin S {x}).pow_mem (Algebra.subset_adjoin rfl) i
  generalize x ^ i = y at h ⊢
  induction h using Submodule.span_induction with
  | mem z hz => exact hm z hz
  | zero => rw [smul_zero]; exact (φ).range.zero_mem
  | add z w _ _ hz hw => rw [smul_add]; exact (φ).range.add_mem hz hw
  | smul a z _ hz =>
    rw [smul_comm]
    exact IsLocalization.isInteger_smul hz

theorem root_cancel (x : R) (h : φ (D.t 1) * x ∈ (φ).range) (hx : x ^ p ∈ (φ).range) :
    x ∈ (φ).range := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := hx
  let t := D.t 1
  have ht : t ^ p ∣ (p : S) := by simpa only [pow_one] using D.t_dvd 1
  have hu : (p : S) ∣ t ^ p := by simpa only [pow_one] using D.dvd_t 1
  have : IsAdicComplete (Ideal.span {t} ^ p) S := by
    rw [Ideal.span_singleton_pow]
    exact IsAdicComplete.span_singleton_of_dvd hu
  have : IsAdicComplete (Ideal.span {t}) S := IsAdicComplete.of_pow hp.out.ne_zero
  have := IsIntegralPerfectoid.isReduced p (A := S)
  have h' : φ (a ^ p - t ^ p * b) = 0 := by
    rw [map_sub, map_mul, map_pow, map_pow, ha, mul_pow, hb, sub_self]
  have h'' := away_kernel (p := p) _ h'
  have he : t * (a ^ p - t ^ p * b) = 0 := by
    apply IsReduced.eq_zero
    refine ⟨p, ?_⟩
    obtain ⟨u, hu⟩ := hu
    set z := a ^ p - t ^ p * b
    have hz : z ^ p = z * z ^ (p - 1) := by rw [← pow_succ', Nat.sub_add_cancel hp.out.pos]
    rw [mul_pow, hu, hz, show (p : S) * u * (z * z ^ (p - 1)) = ((p : S) * z) * (u * z ^ (p - 1)) by
      ring, h'', zero_mul]
  obtain ⟨w, hw, hw', hw''⟩ := IsIntegralPerfectoid.exists_pow_eq_of_mul_eq_zero_of_pow_dvd ht he
  have hv : t ^ p ∣ (a - w) ^ p :=
    ⟨b, by rw [sub_pow_eq_pow_sub_pow_of_natCast_mul_eq_zero hp.out hw', hw'', sub_sub_cancel]⟩
  obtain ⟨v, hv⟩ := (frobeniusModPow_injective_iff ht).mp
    (IsIntegralPerfectoid.frobeniusModPow_injective ht) (a - w) hv
  have hw0 : φ w = 0 := by
    apply (D.unit_t (R := R) 1).mul_left_cancel
    rw [← map_mul, hw, map_zero, mul_zero]
  refine ⟨v, (D.unit_t (R := R) 1).mul_left_cancel ?_⟩
  rw [← map_mul, ← hv, map_sub, hw0, sub_zero, ha]

include D in
theorem root_closed (hx : x ^ p ∈ (φ).range) : x ∈ (φ).range := by
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := IsLocalization.exists_integer_multiple (Submonoid.powers (p : S)) x
  have h : φ (D.t 1) ^ (p * n) * x ∈ (φ).range := by
    have hv : (p : S) ∣ D.t 1 ^ p := by simpa only [pow_one] using D.dvd_t 1
    obtain ⟨z, hz⟩ := hv
    change (p : S) ^ n • x ∈ (φ).range at hn
    rw [Algebra.smul_def] at hn
    rw [pow_mul, ← map_pow, hz, mul_comm (p : S), map_mul, mul_pow, mul_assoc, ← map_pow φ (p : S)]
    exact (φ).range.mul_mem ⟨z ^ n, map_pow _ _ _⟩ hn
  generalize p * n = m at h
  induction m with
  | zero => simpa using h
  | succ m ih =>
    apply ih
    apply D.root_cancel
    · rwa [← mul_assoc, ← pow_succ']
    · rw [mul_pow]
      exact (φ).range.mul_mem ((φ).range.pow_mem ((φ).range.pow_mem ⟨_, rfl⟩ _) _) hx

include D in
theorem iter_root_closed (m : ℕ) (hx : x ^ (p ^ m) ∈ (φ).range) : x ∈ (φ).range := by
  induction m with
  | zero => simpa using hx
  | succ m ih =>
    rw [pow_succ, pow_mul] at hx
    exact ih (D.root_closed hx)

/-- Any integral element of S[1/p] returns to S after multiplication by
one arbitrarily small root. This remains valid when p is a zero divisor. -/
theorem integral_image (n : ℕ) (hx : IsIntegral S x) :
    φ (D.t n) * x ∈ (φ).range := by
  obtain ⟨m, hm⟩ := power_denominator (p := p) hx
  have h : (p : S) ^ m ∣ D.t n ^ (p ^ (n + m)) := by
    rw [pow_add, pow_mul]
    exact dvd_trans (pow_dvd_pow _ (Nat.lt_pow_self hp.out.one_lt).le)
      (pow_dvd_pow_of_dvd (D.dvd_t n) _)
  obtain ⟨z, hz⟩ := h
  apply D.iter_root_closed (n + m)
  have hh := hm (p ^ (n + m))
  rw [Algebra.smul_def] at hh
  rw [mul_pow, ← map_pow, hz, mul_comm ((p : S) ^ m), map_mul, mul_assoc]
  exact (φ).range.mul_mem ⟨_, rfl⟩ hh

include D in
theorem small_integral {n : ℕ} (hx : ∃ a : R, IsIntegral S a ∧ x = (p : R) ^ (n + 1) * a) :
    Small φ p n x := by
  obtain ⟨a, ha, rfl⟩ := hx
  have h : φ (p : S) * a ∈ (φ).range := by
    rw [D.base, map_mul, mul_assoc]
    exact (φ).range.mul_mem ⟨_, rfl⟩ (D.integral_image 0 ha)
  obtain ⟨y, hy⟩ := h
  exact ⟨y, by rw [map_mul, hy, map_pow, map_natCast, pow_succ, mul_assoc]⟩

variable {k d e : ℕ}

/-- Sufficient initial congruence on S[1/p], with two copies of the
small root. The first absorbs integral closure, the second is retained. -/
theorem close_integral (u : S)
    (hx : ∃ a : R, IsIntegral S a ∧ x - φ u = φ (D.t k) ^ 2 * a) :
    ∃ h : S, x = φ h ∧ (p : S) ∣ (h - u) ^ (p ^ k) := by
  obtain ⟨a, ha, he⟩ := hx
  obtain ⟨b, hb⟩ := D.integral_image k ha
  refine ⟨D.t k * b + u, ?_, ?_⟩
  · rw [map_add, map_mul, hb, ← mul_assoc, ← sq, ← he, sub_add_cancel]
  · rw [add_sub_cancel_right, mul_pow]
    exact dvd_mul_of_dvd_left (D.dvd_t k) _

/-- Integral limit, uniform in the approximation and torsion exponents,
with all Cauchy estimates computed in the integral closure in S[1/p]. -/
theorem integral_limit (u z : S) (a b : ℕ → R)
    (ha : ∃ c : R, IsIntegral S c ∧ a 0 - φ u = φ (D.t k) ^ 2 * c)
    (hb : ∃ c : R, IsIntegral S c ∧ b 0 = (p : R) * c)
    (hc : ∀ n, ∃ c : R, IsIntegral S c ∧ a (n + 1) - a n = (p : R) ^ (n + 2) * c)
    (hc' : ∀ n, ∃ c : R, IsIntegral S c ∧ b (n + 1) - b n = (p : R) ^ (n + 2) * c)
    (hd : ∀ n, ∃ c : R, IsIntegral S c ∧
      (p : R) ^ e * (a n) ^ d - φ (u ^ p + p * z) * b n = (p : R) ^ (n + 1) * c) :
    ∃ h : S, u ^ p + p * z ∣ h ^ (p ^ (k + 1) * (e + 1) + d) ∧ (p : S) ∣ (h - u) ^ (p ^ k) := by
  have := IsIntegralPerfectoid.isReduced p (A := S)
  exact radical_limit u z a b away_kernel (D.close_integral u ha)
    (D.small_integral (by simpa using hb)) (fun n ↦ D.small_integral (hc n))
    (fun n ↦ D.small_integral (hc' n)) (fun n ↦ D.small_integral (hd n))

end ScottishTwenty.Kummer.Data
end
