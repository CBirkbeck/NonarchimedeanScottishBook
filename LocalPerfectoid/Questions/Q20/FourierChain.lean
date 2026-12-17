module
public import LocalPerfectoid.Questions.Q20.FourierPhase
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Quantitative Fourier approximation by finite cyclotomic arrays -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Fourier

open Finset Polynomial
open scoped Classical

variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
  {p : ℕ} [Fact p.Prime] (hp : ‖(p : K)‖ < 1)
  (hζ : ∀ s : ℕ, ∃ ξ : K, IsPrimitiveRoot ξ (p ^ s))
  {x y : K} {b d : ℝ} {r s l q j : ℕ} {S : Finset K}

structure Chain (p : ℕ) (ξ : K) (N : ℕ → ℕ) (P : ℕ → K → K) : Prop where
  mono : StrictMono N
  start : 2 ≤ N 0
  init : Seed p ξ (N 0) (P 0)
  bound : ∀ j, Bound p (N j) (P j) (-2 - slope p j * N j)
  step : ∀ j, Progress p (N j) (j + 1) (P j) (N (j + 1)) (P (j + 1))

def coeff (p : ℕ) (N : ℕ → ℕ) (P : ℕ → K → K) (j : ℕ) (z : K) : K :=
  if z ∈ H K p (N j) then P j z else 0

def delta (ξ z : K) : K := (if z = ξ then 1 else 0) - (if z = 1 then 1 else 0)

def speed (p : ℕ) : ℝ := ((p : ℝ) - 1) / (p : ℝ) ^ 3

lemma speed_pos : 0 < speed p := div_pos (sub_pos.mpr preal) (pow_pos rp _)

lemma slope_le : slope p j ≤ 1 - speed p := by
  rw [slope, speed, show 1 - ((p : ℝ) - 1) / (p : ℝ) ^ 3 = 1 - 1 / (p : ℝ) ^ 2 + 1 / (p : ℝ) ^ 3 by
      have := rp (p := p); field_simp; ring]
  exact sub_le_self _ (one_div_pos.mpr (pow_pos rp _)).le

lemma indices (p : ℕ) [Fact p.Prime] :
    ∃ N : ℕ → ℕ, StrictMono N ∧ 2 ≤ N 0 ∧ ∀ j, Ready p (j + 1) (N j) := by
  choose f hf ht using (fun j s ↦ exists_ready p (j + 1) s (Nat.succ_pos _))
  let N : ℕ → ℕ := Nat.rec (motive := fun _ ↦ ℕ) (f 0 2) (fun j n ↦ f (j + 1) n)
  refine ⟨N, strictMono_nat_of_lt_succ (fun j ↦ hf (j + 1) (N j)), (hf 0 2).le, ?_⟩
  rintro (_ | j)
  · exact ht 0 2
  exact ht (j + 1) (N j)

variable {ξ : K} {N : ℕ → ℕ} {P : ℕ → K → K} {m n i : ℕ}
include hp hζ in
lemma chain (hξ : ξ ∈ D K p 1) : ∃ N P, Chain p ξ N P := by
  obtain ⟨N, hN, h0, ht⟩ := indices p
  obtain ⟨P₀, hP₀⟩ := seed hp hζ hξ h0
  let B (j : ℕ) := { Q : K → K // Bound p (N j) Q (-2 - slope p j * N j) }
  let base : B 0 := ⟨P₀, hP₀.bound.mono le_rfl (by nlinarith [zero_lt_slope (p := p)])⟩
  have h (j : ℕ) (Q : B j) :=
    progress hp hζ Q.property (ht j) (hN.monotone (Nat.le_succ _))
  let W : ∀ j, B j := Nat.rec (motive := B) base
    (fun j Q ↦ ⟨(h j Q).choose, (h j Q).choose_spec.final⟩)
  exact ⟨N, fun j ↦ (W j).val, hN, h0, hP₀, fun j ↦ (W j).property,
    fun j ↦ (h j (W j)).choose_spec⟩

omit [CharZero K] [IsUltrametricDist K]
variable (h : Chain p ξ N P)
include h

lemma Chain.stays (hi : i ≤ n) (hx : x ∈ H K p (N i)) (hb : High p (P i x) b) :
    High p (P n x) b := by
  induction n, hi using Nat.le_induction with
  | base => exact hb
  | succ n hn ih => exact (h.step n).old _ (H_mono (h.mono.monotone hn) hx) _ ih

lemma Chain.holds (hi : i ≤ n) (hx : x ∈ H K p (i + 1)) : P n x = P i x := by
  induction n, hi using Nat.le_induction with
  | base => rfl
  | succ n hn ih => exact ((h.step n).hold _ (H_mono (Nat.succ_le_succ hn) hx)).trans ih

omit [Fact p.Prime] in
lemma Chain.tail (hi : i ≤ n) (hx : x ∉ H K p (N i)) :
    High p (coeff p N P n x) (i + 1) := by
  induction n, hi using Nat.le_induction with
  | base => exact .inl (ite_eq_right hx)
  | succ n hn ih =>
    unfold coeff at *
    split
    next h' =>
      by_cases hz : x ∈ H K p (N n)
      · rw [ite_eq_left hz] at ih
        exact (h.step n).old x hz _ ih
      · exact ((h.step n).fresh _ h' hz).mono (by exact_mod_cast Nat.succ_le_succ hn)
    exact .inl rfl

lemma Chain.core (hi : N i ≤ n) (hx : x ∈ H K p (N i)) :
    coeff p N P n x = P (N i) x := by
  have hm := H_mono (h.mono.monotone ((h.mono.id_le i).trans hi)) hx
  rw [coeff, ite_eq_left hm, h.holds hi (H_mono (Nat.le_succ _) hx)]

include hp in
lemma Chain.cauchy [CharZero K] [IsUltrametricDist K]
    (hm : N i ≤ m) (hn : N i ≤ n) (x : K) :
    High p (coeff p N P m x - coeff p N P n x) (i + 1) := by
  by_cases hx : x ∈ H K p (N i)
  · exact .inl (by rw [h.core hm hx, h.core hn hx, sub_self])
  rw [sub_eq_add_neg]
  exact (h.tail ((h.mono.id_le _).trans hm) hx).add hp (h.tail ((h.mono.id_le _).trans hn) hx).neg

lemma Chain.near (hξ : ξ ∈ D K p 1) (j : ℕ) (x : K) :
    High p (coeff p N P j x - delta ξ x) (gain p) := by
  have h1 : x = 1 → x ∈ H K p (N 0) := fun hx ↦ hx ▸ H_one
  have h2 : x = ξ → x ∈ H K p (N 0) := fun hx ↦
    hx ▸ H_mono ((show 1 ≤ 2 by decide).trans h.start) (D_H hξ)
  by_cases hx : x ∈ H K p (N 0)
  · rw [coeff, ite_eq_left (H_mono (h.mono.monotone (Nat.zero_le _)) hx)]
    by_cases hx1 : x = 1
    · subst x
      left
      rw [h.holds (Nat.zero_le _) H_one, h.init.one, delta, ite_eq_right (D_ne hξ).symm,
        ite_eq_left rfl,
        zero_sub, sub_self]
    by_cases hxξ : x = ξ
    · subst x
      rw [h.holds (Nat.zero_le _) (D_H hξ), delta, ite_eq_left rfl, ite_eq_right hx1, sub_zero]
      exact h.init.target
    rw [delta, ite_eq_right hx1, ite_eq_right hxξ, sub_zero, sub_zero]
    exact h.stays (Nat.zero_le j) hx (h.init.other x hx hx1 hxξ)
  rw [delta, ite_eq_right (mt h1 hx), ite_eq_right (mt h2 hx), sub_zero, sub_zero]
  have hc : c p ≤ 1 := by
    rw [c, div_le_iff₀ (sub_pos.mpr preal), one_mul]
    have hh : 2 ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
    linarith
  exact (h.tail (Nat.zero_le j) hx).mono (by rw [gain]; linarith [apos (p := p) (r := 3)])

lemma Chain.fourier (j m : ℕ) :
    High p (∑ z ∈ H K p (N j), z ^ m * coeff p N P j z) (speed p * N j - 2) := by
  rw [sum_congr rfl (g := fun z ↦ z ^ m * P j z) (fun z hz ↦ by rw [coeff, ite_eq_left hz])]
  refine ((h.bound j).fourier _ _).mono ?_
  have ht := mul_le_mul_of_nonneg_right (slope_le (p := p) (j := j))
    (Nat.cast_nonneg (α := ℝ) (N j))
  linarith

omit [Fact p.Prime] in
lemma Chain.cyclotomic (j : ℕ) (z : K) (E : Subfield K)
    (hE : ∀ y ∈ H K p (N j), y ∈ E) : coeff p N P j z ∈ E := by
  unfold coeff
  split
  next hz => exact (h.bound j).mem E hE z (hE z hz)
  exact E.zero_mem

end ScottishTwenty.Fourier
end
