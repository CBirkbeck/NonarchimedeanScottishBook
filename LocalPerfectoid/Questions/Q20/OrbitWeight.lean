module

public import LocalPerfectoid.Questions.Q20.OrbitSurjective
public import Mathlib.Algebra.CharP.Reduced
import Mathlib.Algebra.CharP.Basic
import Mathlib.Tactic.Ring

/-! # A fixed weight for all positive differences of degree less than p

At the third Frobenius power the prescribed displacement divides the
target monomial, up to a unit factorial. The multiplier is invariant
and admits an invariant Frobenius root. Reducedness gives the identity
before taking powers, without cancellation of any nonunit.
-/

@[expose] public section
namespace ScottishTwenty.Orbit

variable {R : Type} [CommRing R]
    (p : ℕ) [hp : Fact p.Prime] (hp0 : (p : R) = 0)
    (g : R →+* R) (hfix : ∀ a, g a = a → ∃ b, g b = b ∧ b ^ p = a)

omit hp in
include hfix in
theorem fixed_roots (x : R) (hx : g x = x) (n : ℕ) :
    ∃ y, g y = y ∧ y ^ (p ^ n) = x := by
  induction n with
  | zero => exact ⟨x, hx, by rw [pow_zero, pow_one]⟩
  | succ n ih =>
    obtain ⟨y, hy, he⟩ := ih
    obtain ⟨z, hz, hz'⟩ := hfix y hy
    exact ⟨z, hz, by rw [pow_succ' p, pow_mul, hz', he]⟩

omit hp in
private theorem coefficient (t r a b F : R) (ht : g t = t) (hr : g r = r)
    (ha : g a = a) (hf : g F = F) (hu : IsUnit F)
    (N m : ℕ) (h₁ : N * m ≤ p * N) (h₂ : (N + 1) * m ≤ 2 * (p * N))
    (h₃ : (p - 1) * (p * m) ≤ N)
    (he : (b ^ p) ^ N = (r ^ p) ^ N * (t ^ (N + 1) * (F * a ^ (p - 1)) ^ p)) :
    ∃ d, g d = d ∧ d * (b ^ (p * m)) ^ N = ((r ^ p * t ^ 2) ^ p * a) ^ N := by
  let v := (↑hu.unit⁻¹ : R)
  have hv : v * F = 1 := hu.val_inv_mul
  have hgv : g v = v := by
    apply hu.mul_right_cancel
    rw [hv]
    simpa only [map_mul, map_one, hf] using congrArg g hv
  let i := p * N - N * m
  let j := 2 * (p * N) - (N + 1) * m
  let k := N - (p - 1) * (p * m)
  refine ⟨(r ^ p) ^ i * t ^ j * a ^ k * v ^ (p * m), ?_, ?_⟩
  · simp only [map_mul, map_pow, ht, hr, ha, hgv]
  · have left : (b ^ (p * m)) ^ N =
        (r ^ p) ^ (N * m) * (t ^ ((N + 1) * m) * (F ^ (p * m) * a ^ ((p - 1) * (p * m)))) := by
      rw [pow_mul b, ← pow_mul (b ^ p), Nat.mul_comm m N, pow_mul (b ^ p), he,
        mul_pow, mul_pow, ← pow_mul (r ^ p), ← pow_mul t, ← pow_mul (F * a ^ (p - 1)),
        mul_pow, ← pow_mul a]
    have right : ((r ^ p * t ^ 2) ^ p * a) ^ N = (r ^ p) ^ (p * N) * t ^ (2 * (p * N)) * a ^ N := by
      rw [mul_pow, ← pow_mul, mul_pow, ← pow_mul t]
    rw [left, right]
    calc
      _ = (r ^ p) ^ (i + N * m) * t ^ (j + (N + 1) * m) * a ^ (k + (p - 1) * (p * m)) * (v * F) ^
        (p * m) := by
        rw [pow_add, pow_add t, pow_add a, mul_pow v]
        ring
      _ = _ := by
        rw [show i + N * m = p * N from Nat.sub_add_cancel h₁,
          show j + (N + 1) * m = 2 * (p * N) from Nat.sub_add_cancel h₂,
          show k + (p - 1) * (p * m) = N from Nat.sub_add_cancel h₃, hv, one_pow, mul_one]

variable [IsReduced R] (t r a b : R)
    (ht : g t = t) (hr : g r = r) (ha : g a = a)
    (he : (b ^ p) ^ (p ^ 3) =
      (r ^ p) ^ (p ^ 3) * (t ^ (p ^ 3 + 1) * (((p - 1).factorial : R) * a ^ (p - 1)) ^ p))

include hp0 hfix ht hr ha he in
theorem weight_core (m : ℕ) (hm : m ≤ p) :
    ∃ w, g w = w ∧ w * b ^ (p * m) = ((r ^ p * t ^ 2) ^ p) * a := by
  cases subsingleton_or_nontrivial R with
  | inl h => exact ⟨0, map_zero _, h.elim _ _⟩
  | inr h =>
    have : CharP R p := (CharP.charP_iff_prime_eq_zero hp.out).mpr hp0
    have hu : IsUnit ((p - 1).factorial : R) := (IsUnit.natCast_factorial_iff_of_charP p).mpr
      (Nat.sub_lt hp.out.pos Nat.one_pos)
    have h₁ : p ^ 3 * m ≤ p * p ^ 3 := (Nat.mul_le_mul_left _ hm).trans_eq (Nat.mul_comm _ _)
    have h₂ : (p ^ 3 + 1) * m ≤ 2 * (p * p ^ 3) := by
      have h₀ : p ^ 3 + 1 ≤ 2 * p ^ 3 := by
        have := pow_pos hp.out.pos 3
        omega
      exact (Nat.mul_le_mul h₀ hm).trans_eq (by rw [Nat.mul_assoc, Nat.mul_comm (p ^ 3)])
    have h₃ : (p - 1) * (p * m) ≤ p ^ 3 :=
      (Nat.mul_le_mul (Nat.sub_le p 1) (Nat.mul_le_mul_left p hm)).trans_eq
        (by rw [pow_succ', pow_two])
    obtain ⟨d, hd, hd'⟩ := coefficient p g t r a b _ ht hr ha (map_natCast _ _) hu _ m
      h₁ h₂ h₃ he
    obtain ⟨w, hw, hw'⟩ := fixed_roots p g hfix d hd 3
    refine ⟨w, hw, iterateFrobenius_inj R p 3 ?_⟩
    rw [iterateFrobenius_def, iterateFrobenius_def, mul_pow, hw', hd']

include hp0 hfix ht hr ha in
theorem weight (_hb : g b = b)
    (he : (b ^ p) ^ (p ^ 3) =
      (r ^ p) ^ (p ^ 3) * (t ^ (p ^ 3 + 1) * (((p - 1).factorial : R) * a ^ (p - 1)) ^ p))
    (m : ℕ) (_hm : 0 < m) (hm' : m < p) :
    ∃ w, g w = w ∧ w * b ^ (p * m) = ((r ^ p * t ^ 2) ^ p) * a :=
  weight_core p hp0 g hfix t r a b ht hr ha he m hm'.le

end ScottishTwenty.Orbit
