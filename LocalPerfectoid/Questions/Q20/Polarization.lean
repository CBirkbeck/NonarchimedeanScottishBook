module

public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

/-! # Polarization up to a positive integer

The dilation operator f(n) ↦ f(2n) separates the monomials of f.
This avoids all restrictions on the residue characteristics.
-/

@[expose] public section
namespace ScottishTwenty.Ordinary
open Finset

variable {R : Type*} [CommRing R]

/-- Saturation with respect to positive integers. -/
def intSat (I : Ideal R) : Ideal R where
  carrier := {x | ∃ n : ℕ, 0 < n ∧ (n : R) * x ∈ I}
  zero_mem' := ⟨1, by decide, by simp⟩
  add_mem' := by
    rintro x y ⟨m, hm, hx⟩ ⟨n, hn, hy⟩
    refine ⟨n * m, Nat.mul_pos hn hm, ?_⟩
    rw [Nat.cast_mul, mul_add, mul_assoc (n : R) m x, mul_comm (n : R) m, mul_assoc (m : R) n y]
    exact I.add_mem (I.mul_mem_left _ hx) (I.mul_mem_left _ hy)
  smul_mem' := by
    rintro a x ⟨n, hn, hx⟩
    exact ⟨n, hn, by rw [smul_eq_mul, mul_left_comm]; exact I.mul_mem_left a hx⟩

theorem le_intSat (I : Ideal R) : I ≤ intSat I :=
  fun _ hx ↦ ⟨1, by decide, by simpa using hx⟩

theorem intSat_of_mul {I : Ideal R} {x : R} {n : ℕ} (hn : 0 < n)
    (h : (n : R) * x ∈ intSat I) : x ∈ intSat I := by
  obtain ⟨m, hm, hx⟩ := h
  exact ⟨m * n, Nat.mul_pos hm hn, by rw [Nat.cast_mul, mul_assoc]; exact hx⟩

private theorem intSat_of_sub {I : Ideal R} {x : R} {a b : ℕ} (hab : a ≠ b)
    (h : ((a : R) - b) * x ∈ intSat I) : x ∈ intSat I := by
  rcases lt_or_gt_of_ne hab with h'|h'
  · apply intSat_of_mul (Nat.sub_pos_of_lt h')
    rw [Nat.cast_sub h'.le, ← neg_sub, neg_mul]
    exact (intSat I).neg_mem h
  · apply intSat_of_mul (Nat.sub_pos_of_lt h')
    rwa [Nat.cast_sub h'.le]

private theorem dilation (I : Ideal R) {k : ℕ} (s : Finset ℕ) (c : ℕ → R) (hk : k ∉ s)
    (h : ∀ m : ℕ, ∑ i ∈ insert k s, (m : R) ^ i * c i ∈ intSat I) :
    c k ∈ intSat I := by
  induction s using Finset.induction_on generalizing c with
  | empty => simpa using h 1
  | insert j s hj ih =>
    have hkj : k ≠ j := fun e ↦ hk (e ▸ mem_insert_self _ _)
    have hks : k ∉ s := fun e ↦ hk (mem_insert_of_mem e)
    have h2 : (2 : ℕ) ^ k ≠ 2 ^ j :=
      (pow_right_strictMono₀ (by decide : 1 < (2 : ℕ))).injective.ne hkj
    apply intSat_of_sub h2
    let d (i : ℕ) := ((((2 : ℕ) ^ i : R) - ((2 : ℕ) ^ j : R)) * c i)
    rw [Nat.cast_pow, Nat.cast_pow]
    apply ih d hks
    intro m
    have hm := (intSat I).sub_mem (h (2 * m)) ((intSat I).mul_mem_left ((2 : ℕ) ^ j : R) (h m))
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib] at hm
    have he : ∑ i ∈ insert k (insert j s), (m : R) ^ i * d i ∈ intSat I := by
      convert hm using 1
      apply sum_congr rfl
      intro i _
      simp only [d, Nat.cast_mul]
      ring
    rw [insert_comm, sum_insert (by simp [hj, hkj.symm]), show d j = 0 by simp [d],
      mul_zero, zero_add] at he
    exact he

private theorem linear_part {I J : Ideal R} (n : ℕ)
    (h : ∀ x ∈ J, ∀ z ∈ J, x ^ (n + 1) * z ∈ intSat I)
    (x : R) (hx : x ∈ J) (y : R) (hy : y ∈ J) (z : R) (hz : z ∈ J) :
    x ^ n * (y * z) ∈ intSat I := by
  let c (i : ℕ) := y ^ i * x ^ (n + 1 - i) * ((n + 1).choose i : R) * z
  have hh : c 1 ∈ intSat I := by
    apply dilation I ((range (n + 1 + 1)).erase 1) c (notMem_erase _ _)
    intro m
    rw [insert_erase (show 1 ∈ range (n + 1 + 1) by simp)]
    have h1 := h ((m : R) * y + x) (J.add_mem (J.mul_mem_left _ hy) hx) z hz
    rw [add_pow, sum_mul] at h1
    convert h1 using 1
    apply sum_congr rfl
    intro i _
    unfold c
    rw [mul_pow]
    ring
  simp only [c, pow_one, Nat.add_sub_cancel, Nat.choose_one_right] at hh
  apply intSat_of_mul (Nat.succ_pos n)
  convert hh using 1
  ring

private theorem polar_step {I J : Ideal R} (hi : J * J = J) (n : ℕ)
    (h : ∀ x ∈ J, ∀ z ∈ J, x ^ n * z ∈ intSat I) : J ≤ intSat I := by
  induction n with
  | zero =>
    intro x hx
    simpa using h 0 J.zero_mem x hx
  | succ n ih =>
    apply ih
    intro x hx z hz
    have hz' : z ∈ J • J := show z ∈ J * J from hi.symm ▸ hz
    refine Submodule.smul_induction_on hz' (fun y hy w hw ↦ linear_part n h x hx y hy w hw) ?_
    exact fun a b ha hb ↦ by rw [mul_add]; exact (intSat I).add_mem ha hb

/-- If J is idempotent and every Nth power from J lands in I, then
every element of J belongs to I up to a positive integer multiple. -/
theorem polarize {I J : Ideal R} (hi : J * J = J) (n : ℕ)
    (h : ∀ x ∈ J, x ^ n ∈ I) : J ≤ intSat I :=
  polar_step hi n fun x hx z _ ↦ le_intSat I (I.mul_mem_right z (h x hx))

end ScottishTwenty.Ordinary
