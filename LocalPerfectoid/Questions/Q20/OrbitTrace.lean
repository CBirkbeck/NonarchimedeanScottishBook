module

public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Data.Nat.Factorial.NatCast
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Hom.End
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring

/-! # Difference operators for an action of period p

The trace is the last possible nonzero difference. For a translation
by a fixed element, the n-th difference of the n-th power equals the
factorial times the n-th power of the translation.
-/

@[expose] public section
namespace ScottishTwenty.Orbit

open Function Finset

variable {R : Type} [CommRing R] (p : ℕ) [hp : Fact p.Prime]
    (hp0 : (p : R) = 0) (g : R →+* R)

/-- The additive difference attached to an endomorphism. -/
def diff (g : R →+* R) (x : R) := g x - x

open Polynomial in
private theorem geom {S : Type} [Ring S] [CharP S p] (s : S) :
    ∑ i ∈ range p, s ^ i = (s - 1) ^ (p - 1) := by
  have h : ∑ i ∈ range p, (X : (ZMod p)[X]) ^ i = (X - 1) ^ (p - 1) := by
    apply mul_right_cancel₀ (show (X : (ZMod p)[X]) - 1 ≠ 0 by
      simpa only [map_one] using X_sub_C_ne_zero (1 : ZMod p))
    rw [geom_sum_mul, ← pow_succ, Nat.sub_add_cancel hp.out.pos, sub_pow_char, one_pow]
  let f := ZMod.castHom (dvd_refl p) S
  have hf (a : ZMod p) : Commute (f a) s := by
    rw [← ZMod.natCast_zmod_val a, map_natCast]
    exact Nat.cast_commute _ _
  let q := eval₂RingHom' f s hf
  have hq : q X = s := eval₂_X f s
  simpa only [map_sum, map_pow, map_sub, map_one, hq] using congrArg q h

include hp0 in
/-- The trace identity does not require the endomorphism to be periodic. -/
theorem trace (x : R) : ∑ i ∈ range p, g^[i] x = (diff g)^[p - 1] x := by
  cases subsingleton_or_nontrivial R with
  | inl h => exact h.elim _ _
  | inr h =>
    have : Nontrivial (AddMonoid.End R) := ⟨0, 1, fun H ↦
      zero_ne_one (congrArg (fun a : AddMonoid.End R ↦ a (1 : R)) H)⟩
    have : CharP (AddMonoid.End R) p := by
      apply (CharP.charP_iff_prime_eq_zero hp.out).mpr
      ext x
      rw [AddMonoid.End.natCast_apply, nsmul_eq_mul, hp0, zero_mul]
      rfl
    let e : AddMonoid.End R →+ R :=
      { toFun := fun h ↦ h x
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    have H := congrArg e (geom (S := AddMonoid.End R) p g.toAddMonoidHom)
    rw [map_sum] at H
    exact H

include hp0 in
theorem nilpotent (hg : ∀ x, g^[p] x = x) (x : R) : (diff g)^[p] x = 0 := by
  have he : (diff g)^[p] x = diff g ((diff g)^[p - 1] x) := by
    rw [← iterate_succ_apply' (diff g), Nat.succ_eq_add_one, Nat.sub_add_cancel hp.out.pos]
  rw [he, ← trace p hp0, diff, map_sum, sub_eq_zero]
  have H := sum_range_succ' (fun i ↦ g^[i] x) p
  rw [sum_range_succ, hg] at H
  exact (add_right_cancel (show (∑ i ∈ range p, g (g^[i] x)) + x =
    (∑ i ∈ range p, g^[i] x) + x by
      simp only [iterate_succ_apply', iterate_zero_apply] at H
      exact H.symm))

theorem diff_add (x y : R) : diff g (x + y) = diff g x + diff g y := by
  unfold diff
  rw [map_add]
  ring

theorem diff_mul (c x : R) : diff g (c * x) = c * diff g x + diff g c * g x := by
  unfold diff
  rw [map_mul]
  ring

theorem diff_fixed {a : R} (ha : g a = a) (x : R) : diff g (a * x) = a * diff g x := by
  rw [diff_mul, show diff g a = 0 by rw [diff, ha, sub_self], zero_mul, add_zero]

theorem diff_commutes (x : R) : diff g (g x) = g (diff g x) := (map_sub _ _ _).symm

theorem diff_product (c : R) (hc : g (diff g c) = diff g c) (n : ℕ) (x : R) :
    (diff g)^[n + 1] (c * x) = c * (diff g)^[n + 1] x + (n + 1 : R) * diff g c * g
    ((diff g)^[n] x) := by
  induction n with
  | zero => simpa only [Nat.cast_zero, zero_add, one_mul, iterate_one, iterate_zero_apply]
      using diff_mul g c x
  | succ n ih =>
    rw [iterate_succ_apply', ih, diff_add, diff_mul,
      diff_fixed g (a := (n + 1 : R) * diff g c)
      (by rw [map_mul, map_add, map_natCast, map_one, hc]),
      diff_commutes, ← iterate_succ_apply' (diff g), ← iterate_succ_apply' (diff g), Nat.cast_succ]
    ring

theorem top_pow (c : R) (hc : g (diff g c) = diff g c) (n : ℕ) :
    (diff g)^[n] (c ^ n) = (n.factorial : R) * (diff g c) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hf : g ((n.factorial : R) * (diff g c) ^ n) = (n.factorial : R) * (diff g c) ^ n := by
      rw [map_mul, map_natCast, map_pow, hc]
    rw [pow_succ' c, diff_product g c hc, iterate_succ_apply', ih, diff, hf, sub_self,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
    ring

theorem top (c : R) (hc : g (diff g c) = diff g c) (n : ℕ) :
    ∃ x : R, (diff g)^[n] x = (n.factorial : R) * (diff g c) ^ n :=
  ⟨c ^ n, top_pow g c hc n⟩

end ScottishTwenty.Orbit
