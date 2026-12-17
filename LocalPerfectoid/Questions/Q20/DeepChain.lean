module
public import LocalPerfectoid.Questions.Q20.DeepPhase
public import LocalPerfectoid.Questions.Q20.FourierProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Sharp decay and stability at arbitrary primitive levels -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Fourier.Deep

open Finset Polynomial
open scoped Classical

variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
  {p : ℕ} [Fact p.Prime] (hp : ‖(p : K)‖ < 1)
  (hζ : ∀ s : ℕ, ∃ ξ : K, IsPrimitiveRoot ξ (p ^ s))
  {x y : K} {b d : ℝ} {r s l q j : ℕ} {S : Finset K}

variable {u : ℕ}

structure Chain (p u : ℕ) (ξ : K) (N : ℕ → ℕ) (P : ℕ → K → K) : Prop where
  mono : StrictMono N
  start : u ≤ N 0
  init : Seed p u ξ (N 0) (P 0)
  bound : ∀ j, Bound p (N j) (P j) (-(u : ℝ) - slope p u j * N j)
  step : ∀ j, Progress p u (N j) (j + 1) (P j) (N (j + 1)) (P (j + 1))

def speed (p u : ℕ) : ℝ := 1 / (p : ℝ) ^ u - 1 / (p : ℝ) ^ (2 * u + 1)

lemma slope_le : slope p u j ≤ 1 - speed p u := by
  rw [slope, speed]
  linarith [one_div_pos.mpr (pow_pos (rp (p := p)) (2 * u + 1 + j))]

lemma indices (p u : ℕ) [Fact p.Prime] :
    ∃ N : ℕ → ℕ, StrictMono N ∧ u ≤ N 0 ∧ ∀ j, Ready p u (j + 1) (N j) := by
  choose f hf ht using (fun j s ↦ exists_ready p u (j + 1) s (Nat.succ_pos _))
  let N : ℕ → ℕ := Nat.rec (motive := fun _ ↦ ℕ) (f 0 u) (fun j n ↦ f (j + 1) n)
  refine ⟨N, strictMono_nat_of_lt_succ (fun j ↦ hf (j + 1) (N j)), (hf 0 u).le, ?_⟩
  rintro (_ | j)
  · exact ht 0 u
  exact ht (j + 1) (N j)

variable {ξ : K} {N : ℕ → ℕ} {P : ℕ → K → K} {m n i : ℕ}
include hp hζ in
lemma chain (hξ : ξ ∈ D K p u) : ∃ N P, Chain p u ξ N P := by
  obtain ⟨N, hN, h0, ht⟩ := indices p u
  obtain ⟨P₀, hP₀⟩ := seed hp hζ hξ h0
  let B (j : ℕ) := { Q : K → K // Bound p (N j) Q (-(u : ℝ) - slope p u j * N j) }
  let base : B 0 :=
    ⟨P₀, hP₀.bound.mono le_rfl
    (by nlinarith [zero_lt_slope (p := p) (D_pos hξ), Nat.cast_nonneg (α := ℝ) u])⟩
  have h (j : ℕ) (Q : B j) :=
    progress hp hζ Q.property (ht j) (hN.monotone (Nat.le_succ _))
  let W : ∀ j, B j := Nat.rec (motive := B) base
    (fun j Q ↦ ⟨(h j Q).choose, (h j Q).choose_spec.final⟩)
  exact ⟨N, fun j ↦ (W j).val, hN, h0, hP₀, fun j ↦ (W j).property,
    fun j ↦ (h j (W j)).choose_spec⟩

omit [CharZero K] [IsUltrametricDist K]
variable (h : Chain p u ξ N P)
include h

lemma Chain.stays (hi : i ≤ n) (hx : x ∈ H K p (N i)) (hb : High p (P i x) b) :
    High p (P n x) b := by
  induction n, hi using Nat.le_induction with
  | base => exact hb
  | succ n hn ih => exact (h.step n).old _ (H_mono (h.mono.monotone hn) hx) _ ih

lemma Chain.holds (hi : i ≤ n) (hx : x ∈ H K p (u + (i + 1))) : P n x = P i x := by
  induction n, hi using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    exact ((h.step n).hold _ (H_mono (Nat.add_le_add_left (Nat.succ_le_succ hn) u) hx)).trans ih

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
  rw [coeff, ite_eq_left hm, h.holds hi (H_mono (show N i ≤ u + (N i + 1) by omega) hx)]

include hp in
lemma Chain.cauchy [CharZero K] [IsUltrametricDist K]
    (hm : N i ≤ m) (hn : N i ≤ n) (x : K) :
    High p (coeff p N P m x - coeff p N P n x) (i + 1) := by
  by_cases hx : x ∈ H K p (N i)
  · exact .inl (by rw [h.core hm hx, h.core hn hx, sub_self])
  rw [sub_eq_add_neg]
  exact (h.tail ((h.mono.id_le _).trans hm) hx).add hp (h.tail ((h.mono.id_le _).trans hn) hx).neg

lemma Chain.near (hξ : ξ ∈ D K p u) (j : ℕ) (x : K) :
    High p (coeff p N P j x - delta ξ x) (gain p u) := by
  have h1 : x = 1 → x ∈ H K p (N 0) := fun hx ↦ hx ▸ H_one
  have h2 : x = ξ → x ∈ H K p (N 0) := fun hx ↦
    hx ▸ H_mono h.start (D_H hξ)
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
      rw [h.holds (Nat.zero_le _) (H_mono (show u ≤ u + (0 + 1) by omega) (D_H hξ)), delta,
        ite_eq_left rfl, ite_eq_right hx1, sub_zero]
      exact h.init.target
    rw [delta, ite_eq_right hx1, ite_eq_right hxξ, sub_zero, sub_zero]
    exact h.stays (Nat.zero_le j) hx (h.init.other x hx hx1 hxξ)
  rw [delta, ite_eq_right (mt h1 hx), ite_eq_right (mt h2 hx), sub_zero, sub_zero]
  refine (h.tail (Nat.zero_le j) hx).mono ?_
  rw [gain_eq, Nat.cast_zero, zero_add]
  exact one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ preal.le) |>.trans (by norm_num)

lemma Chain.fourier (j m : ℕ) :
    High p (∑ z ∈ H K p (N j), z ^ m * coeff p N P j z) (speed p u * N j - u) := by
  rw [sum_congr rfl (g := fun z ↦ z ^ m * P j z) (fun z hz ↦ by rw [coeff, ite_eq_left hz])]
  refine ((h.bound j).fourier _ _).mono ?_
  have ht := mul_le_mul_of_nonneg_right (slope_le (p := p) (u := u) (j := j))
    (Nat.cast_nonneg (α := ℝ) (N j))
  linarith

omit [Fact p.Prime] in
lemma Chain.cyclotomic (j : ℕ) (z : K) (E : Subfield K)
    (hE : ∀ y ∈ H K p (N j), y ∈ E) : coeff p N P j z ∈ E := by
  unfold coeff
  split
  next hz => exact (h.bound j).mem E hE z (hE z hz)
  exact E.zero_mem

variable {ι : Type*} [Fintype ι]
omit h in
include hp hζ in
lemma Chain.product [CharZero K] [IsUltrametricDist K] {N : ℕ → ℕ} {P : ℕ → K → K} {ξ : K}
    (h : Chain p u ξ N P) (j : ℕ) (σ : ι → K →+* K) (hσ : ∀ i z, ‖σ i z‖ = ‖z‖)
    (t : ι → ℕ) (hx : x ∈ H K p (N j)) :
    High p (folded p (N j) (fun i ↦ twist (coeff p N P j) (σ i) (t i)) x)
      ((Fintype.card ι * speed p u - 1) * N j - u * Fintype.card ι) := by
  refine (folded_bound hp _ hx (fun i ↦ twist_bound hζ (h.fourier j) (σ i) (hσ i) (t i))).mono ?_
  exact le_of_eq (by ring)

end ScottishTwenty.Fourier.Deep
end
