module

public import LocalPerfectoid.Questions.Q20.OrbitTrace
import Mathlib.Tactic.Ring
import Mathlib.Algebra.CharP.Basic

/-! # Frobenius surjectivity by induction on the difference filtration

A displacement bound for translations by fixed elements gives the
correction in every nonzero degree of the filtration. The fixed-ring
hypothesis takes care of degree zero.
-/

@[expose] public section
namespace ScottishTwenty.Orbit

open Function

variable {R : Type} [CommRing R] (p : ℕ) [hp : Fact p.Prime]
    (hp0 : (p : R) = 0) (g : R →+* R)

theorem iter_fixed {a : R} (ha : g a = a) (n : ℕ) (x : R) :
    (diff g)^[n] (a * x) = a * (diff g)^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', ih, diff_fixed g ha, iterate_succ_apply']

theorem iter_sub (n : ℕ) (x y : R) :
    (diff g)^[n] (x - y) = (diff g)^[n] x - (diff g)^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', ih, iterate_succ_apply', iterate_succ_apply']
    unfold diff
    rw [map_sub]
    ring

theorem iter_frob [CharP R p] (n : ℕ) (x : R) :
    (diff g)^[n] (x ^ p) = ((diff g)^[n] x) ^ p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', ih, iterate_succ_apply', diff, diff, map_pow, sub_pow_char]

/-- A fixed multiple of the m-th power of a translation occurs as an
m-th difference, whenever the factorial is invertible. -/
theorem top_multiple [CharP R p] (m : ℕ) (hm : m < p)
    (z : R) (hz : g (diff g z) = diff g z) (a : R) (ha : g a = a) :
    ∃ y, (diff g)^[m] y = a * diff g z ^ m := by
  have hu : IsUnit (m.factorial : R) := (IsUnit.natCast_factorial_iff_of_charP p).mpr hm
  let b := a * (↑hu.unit⁻¹ : R)
  have hb : b * (m.factorial : R) = a := by
    unfold b
    rw [mul_assoc, hu.val_inv_mul, mul_one]
  have hf : g b = b := by
    apply hu.mul_right_cancel
    rw [hb, ← ha]
    exact (show g b * (m.factorial : R) = g a by
      simpa only [map_mul, map_natCast] using congrArg g hb)
  obtain ⟨x, hx⟩ := top g z hz m
  exact ⟨b * x, by rw [iter_fixed g hf, hx, ← mul_assoc, hb]⟩

variable (hg : ∀ x, g^[p] x = x)
    (hfix : ∀ a, g a = a → ∃ b, g b = b ∧ b ^ p = a)
    (u : R) (hu : g u = u)
    (hs : ∀ x y : R, u * x = y ^ p → ∃ z : R, z ^ p = x)
    (hstep : ∀ c : R, g (diff g c) = diff g c → ∀ m : ℕ, 0 < m → m < p →
      ∃ z w : R, g (diff g z) = diff g z ∧ g w = w ∧ w * diff g z ^ (p * m) = u * diff g c)

include hfix hu hs hstep in
theorem filtered [CharP R p] (m : ℕ) (hm : m < p) (x : R) (hx : (diff g)^[m + 1] x = 0) :
    ∃ y : R, y ^ p = x := by
  induction m generalizing x with
  | zero =>
    have he : g x = x := sub_eq_zero.mp (show diff g x = 0 from hx)
    obtain ⟨b, _, hb⟩ := hfix x he
    exact ⟨b, hb⟩
  | succ m ih =>
    let c := (diff g)^[m] x
    have he : (diff g)^[m + 1] x = diff g c := iterate_succ_apply' _ _ _
    have hc : g (diff g c) = diff g c := by
      rw [iterate_succ_apply', he] at hx
      exact sub_eq_zero.mp hx
    obtain ⟨z, w, hz, hw, hzw⟩ := hstep c hc (m + 1) (Nat.succ_pos m) hm
    obtain ⟨a, ha, ha'⟩ := hfix w hw
    obtain ⟨y, hy⟩ := top_multiple p g (m + 1) hm z hz a ha
    have hr : (diff g)^[m + 1] (u * x - y ^ p) = 0 := by
      rw [iter_sub, iter_fixed g hu, iter_frob p g, he, hy, mul_pow, ha', ← pow_mul,
        Nat.mul_comm (m + 1), hzw, sub_self]
    obtain ⟨b, hb⟩ := ih (Nat.lt_of_succ_lt hm) _ hr
    exact hs x (b + y) (by rw [add_pow_char, hb, sub_add_cancel])

include hp0 hg hfix hu hs hstep in
/-- Surjectivity needs neither reducedness nor faithfulness of the action. -/
theorem surjective : ∀ x : R, ∃ y : R, y ^ p = x := by
  cases subsingleton_or_nontrivial R with
  | inl h => exact fun x ↦ ⟨x, h.elim _ _⟩
  | inr h =>
    have : CharP R p := (CharP.charP_iff_prime_eq_zero hp.out).mpr hp0
    intro x
    apply filtered p g hfix u hu hs hstep (p - 1) (Nat.sub_lt hp.out.pos Nat.one_pos) x
    rw [Nat.sub_add_cancel hp.out.pos]
    exact nilpotent p hp0 g hg x

end ScottishTwenty.Orbit
