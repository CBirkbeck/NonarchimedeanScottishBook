module
public import LocalPerfectoid.Questions.Q20.FourierRoots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Truncated cyclotomic factors with direct Fourier bounds -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Fourier

open Finset Polynomial
open scoped Classical

variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
  {p : ℕ} [Fact p.Prime] (hp : ‖(p : K)‖ < 1)
  (hζ : ∀ s : ℕ, ∃ ξ : K, IsPrimitiveRoot ξ (p ^ s))
  {x y : K} {b d : ℝ} {r s l q j : ℕ} {S : Finset K}

def F (S : Finset K) (x : K) := ∏ z ∈ S, (x - z) / (1 - z)

structure Bound (p N : ℕ) (P : K → K) (b : ℝ) : Prop where
  val : ∀ s : ℕ, ∀ z ∈ H K p s, High p (P z) b
  fourier : ∀ s m : ℕ, High p (∑ z ∈ H K p s, z ^ m * P z) (s + b)
  mem : ∀ E : Subfield K, (∀ z ∈ H K p N, z ∈ E) → ∀ z ∈ E, P z ∈ E

variable {P : K → K}

omit [IsUltrametricDist K] in
include hp hζ in
lemma sum_power (s m : ℕ) : High p (∑ z ∈ H K p s, z ^ m) s := by
  by_cases h : ∀ z ∈ H K p s, z ^ m = 1
  · right
    rw [sum_congr rfl (g := fun _ ↦ (1 : K)) h, sum_const, nsmul_eq_mul, mul_one, card_H hζ,
        Nat.cast_pow, v_pow, v_p hp, mul_one]
  · left
    push Not at h
    obtain ⟨y, hy, hne⟩ := h
    have he : y ^ m * ∑ z ∈ H K p s, z ^ m = ∑ z ∈ H K p s, z ^ m := by
      rw [mul_sum]
      apply sum_bij (fun z _ ↦ y * z)
      · intro z hz
        rw [mem_H, mul_pow, mem_H.mp hy, mem_H.mp hz, one_mul]
      · exact fun _ _ _ _ ↦ mul_left_cancel₀ (H_ne hy)
      · intro z hz
        exact ⟨z / y, mem_H.mpr (by rw [div_pow, mem_H.mp hy, mem_H.mp hz, div_one]),
          mul_div_cancel₀ _ (H_ne hy)⟩
      · intros; rw [mul_pow]
    by_contra h0
    exact hne ((mul_eq_right₀ h0).mp he)

omit [CharZero K] [IsUltrametricDist K] in
lemma Bound.mono (h : Bound p r P b) (hr : r ≤ s) (hb : d ≤ b) :
    Bound p s P d where
  val n z hz := (h.val n z hz).mono hb
  fourier n m := (h.fourier n m).mono (by linarith)
  mem E he := h.mem E (fun z hz ↦ he z (H_mono hr hz))

include hp in
lemma Bound.sub (h : Bound p s P b) (m : ℕ) (hy : y ∈ H K p s) :
    Bound p s (fun z ↦ P z * (z ^ m - y)) b := by
  have ht : High p y 0 := .inr (H_v hy).ge
  constructor
  · intro l z hz
    have hu : High p (z ^ m) 0 := .inr (by rw [v_pow, H_v hz, mul_zero])
    exact ((h.val l z hz).mul (by rw [sub_eq_add_neg]; exact hu.add hp ht.neg)).mono
      (by linarith)
  · intro l n
    rw [sum_congr rfl (g := fun z ↦ z ^ (n + m) * P z - z ^ n * P z * y)
      (fun z _ ↦ by ring), sum_sub_distrib, ← sum_mul, sub_eq_add_neg]
    exact (h.fourier l _).add hp (((h.fourier l _).mul ht).mono (by linarith)).neg
  · intro E he z hz
    exact E.mul_mem (h.mem E he z hz) (E.sub_mem (E.pow_mem hz m) (he y hy))

omit [CharZero K] [IsUltrametricDist K] [Fact p.Prime] in
lemma Bound.const_mul (h : Bound p s P b) (hy : High p y d)
    (hm : ∀ E : Subfield K, (∀ z ∈ H K p s, z ∈ E) → y ∈ E) :
    Bound p s (fun z ↦ P z * y) (b + d) where
  val l z hz := (h.val l z hz).mul hy
  fourier l m := by
    simp only [← mul_assoc, ← sum_mul]
    exact ((h.fourier l m).mul hy).mono (by linarith)
  mem E he z hz := E.mul_mem (h.mem E he z hz) (hm E he)

include hp hζ
lemma Bound.factor (h : Bound p l P b) (hs : l ≤ s) (hr : r ≤ s)
    (hS : S ⊆ D K p r) (m : ℕ) :
    Bound p s (fun z ↦ P z * F S (z ^ m)) (b - #S * a p r) := by
  induction S using Finset.induction_on with
  | empty => simpa [F] using h.mono hs (le_refl b)
  | @insert y S hy ih =>
    have hy' := hS (mem_insert_self _ _)
    have hm := H_mono hr (D_H hy')
    have hv : High p ((1 - y)⁻¹) (-a p r) := by
      right
      rw [← one_div, v_div one_ne_zero (sub_ne_zero.mpr (D_ne hy').symm), v_D hp hζ hy', v_one]
      linarith
    have h' := ((ih (fun z hz ↦ hS (mem_insert_of_mem hz))).sub hp m hm).const_mul hv
      (fun E he ↦ E.inv_mem (E.sub_mem E.one_mem (he _ hm)))
    rw [card_insert_of_notMem hy, Nat.cast_add, Nat.cast_one,
      show b - ((#S : ℝ) + 1) * a p r = (b-#S * a p r) + (-a p r) by ring]
    convert h' using 1
    funext z
    rw [F, F, prod_insert hy, div_eq_mul_inv]
    ring

omit hp hζ [IsUltrametricDist K] [CharZero K] in
lemma F_one (hS : S ⊆ D K p r) : F S 1 = 1 :=
  prod_eq_one fun _ hz ↦ div_self (sub_ne_zero.mpr (D_ne (hS hz)).symm)

omit hp hζ [IsUltrametricDist K] [CharZero K] in
lemma F_zero (hx : x ∈ S) : F S x = 0 :=
  prod_eq_zero hx (by rw [sub_self, zero_div])

lemma F_close (hS : S ⊆ D K p s) (hx : x ∈ D K p l) (hl : l < s) :
    High p (F S x - 1) (a p l - a p s) := by
  induction S using Finset.induction_on with
  | empty => exact .inl (by simp [F])
  | @insert y S hy ih =>
    have hy' := hS (mem_insert_self _ _)
    have hne := sub_ne_zero.mpr (D_ne hy').symm
    have ht : High p ((x - y) / (1 - y)) 0 := by
      right
      have hx' : x ≠ y := fun he ↦ (mem_sdiff.mp hy').2
        (H_mono (show l ≤ s - 1 by omega) (he ▸ D_H hx))
      rw [v_div (sub_ne_zero.mpr hx') hne, v_sub_comm, v_gap hp hζ hy' (D_H hx) hl, v_D hp hζ hy',
        sub_self]
    have hu : High p ((x - y) / (1 - y) - 1) (a p l - a p s) := by
      right
      rw [div_sub_one hne, show x - y - (1 - y) = x - 1 by ring,
        v_div (sub_ne_zero.mpr (D_ne hx)) hne, v_D hp hζ hy', v_sub_comm, v_D hp hζ hx]
    rw [show F (insert y S) x - 1 = ((x - y) / (1 - y) - 1) + (x - y) / (1 - y) * (F S x - 1) by
      rw [F, F, prod_insert hy]; ring]
    exact hu.add hp ((ht.mul (ih (fun z hz ↦ hS (mem_insert_of_mem hz)))).mono (by linarith))

lemma F_stable (hS : S ⊆ D K p s) (hx : x ∈ H K p l) (hl : l < s) : High p (F S x) 0 := by
  by_cases h : x ∈ H K p 0
  · rw [mem_H, pow_zero, pow_one] at h
    rw [h, F_one hS]
    exact .inr v_one.ge
  obtain ⟨r, _, hr, hx⟩ := exists_D hx h
  have ht := (F_close hp hζ hS hx (hr.trans_lt hl)).mono
    (sub_nonneg.mpr (a_decr (p := p) (hr.trans_lt hl)).le)
  simpa using ht.add hp (show High p (1 : K) 0 from .inr v_one.ge)

lemma F_bound (hS : S ⊆ D K p s) (hx : x ∉ S) :
    v p (F S x) = (∑ y ∈ S, v p (x - y)) - #S * a p s := by
  have hne (y : K) (hy : y ∈ S) : x - y ≠ 0 := sub_ne_zero.mpr (fun he ↦ hx (he ▸ hy))
  have hn (y : K) (hy : y ∈ S) := sub_ne_zero.mpr (D_ne (hS hy)).symm
  rw [F, v_prod _ _ (fun y hy ↦ div_ne_zero (hne y hy) (hn y hy)),
    sum_congr rfl (g := fun y ↦ v p (x - y) - a p s) (fun y hy ↦ by
      rw [v_div (hne y hy) (hn y hy), v_D hp hζ (hS hy)]),
    sum_sub_distrib, sum_const, nsmul_eq_mul]

lemma F_above (hS : S ⊆ D K p s) (hx : x ∈ D K p l) (hl : s < l) :
    v p (F S x) = #S * (a p l - a p s) := by
  have h : x ∉ S := fun h ↦ (mem_sdiff.mp hx).2
    (H_mono (show s ≤ l - 1 by omega) (D_H (hS h)))
  rw [F_bound hp hζ hS h,
    sum_congr rfl (g := fun _ ↦ a p l) (fun y hy ↦ v_gap hp hζ hx (D_H (hS hy)) hl),
    sum_const, nsmul_eq_mul, mul_sub]

lemma Balanced.factor (hr : r < s) (hS : Balanced p r s q S) (hx : x ∈ D K p s) :
    High p (F S x) (((q : ℝ) / (p : ℝ) ^ r) * ((s : ℝ) - r - 1 - c p)) := by
  by_cases h : x ∈ S
  · exact .inl (F_zero h)
  right
  rw [F_bound hp hζ hS.1 h, hS.size hζ hr]
  linear_combination hS.lower hp hζ hr hx

lemma Balanced.factor_improved (hr : r < s) (hS : Balanced p r s 1 S) (hx : x ∈ D K p s) :
    High p (F (D K p s \ S) x) ((1 - 1 / (p : ℝ) ^ r) * ((s : ℝ) - 1 - c p) + r / (p : ℝ) ^ r) := by
  by_cases h : x ∈ S
  · right
    rw [F_bound hp hζ (hS.compl hζ hr).1 (fun hh ↦ (mem_sdiff.mp hh).2 h),
        hS.improved hp hζ hr h, (hS.compl hζ hr).size hζ hr,
        Nat.cast_sub (Nat.one_le_pow _ _ ppos), Nat.cast_pow, Nat.cast_one]
    have hp0 : (p : ℝ) ≠ 0 := (zero_lt_one.trans preal).ne'
    field_simp
    exact le_of_eq (by ring)
  exact .inl (F_zero (mem_sdiff.mpr ⟨hx, h⟩))

end ScottishTwenty.Fourier
end
