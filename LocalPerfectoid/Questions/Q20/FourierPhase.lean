module
public import LocalPerfectoid.Questions.Q20.FourierSeed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Polynomial extension through a block of cyclotomic levels -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Fourier

open Finset Polynomial
open scoped Classical

variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
  {p : ℕ} [Fact p.Prime] (hp : ‖(p : K)‖ < 1)
  (hζ : ∀ s : ℕ, ∃ ξ : K, IsPrimitiveRoot ξ (p ^ s))
  {x y : K} {b d : ℝ} {r s l q j : ℕ} {S : Finset K}

def keep (p j : ℕ) := p ^ (3 + j) - ((p - 1) * p ^ j + 1)

def Ready (p j N : ℕ) : Prop :=
  (3 + j) + j ≤ N ∧
  2 + (j : ℝ) + slope p j * ((3 + j : ℕ) + j + c p) ≤ (slope p j - slope p (j - 1)) * N

structure Progress (p N j : ℕ) (P : K → K) (s : ℕ) (Q : K → K) : Prop where
  bound : Bound p s Q (-2 - slope p (j - 1) * N - slope p j * (s - N))
  hold : ∀ x ∈ H K p j, Q x = P x
  old : ∀ x ∈ H K p N, ∀ b, High p (P x) b → High p (Q x) b
  fresh : ∀ x ∈ H K p s, x ∉ H K p N → High p (Q x) j

omit [Fact p.Prime] in
lemma keep_le : keep p j ≤ p ^ (3 + j) := Nat.sub_le _ _

lemma slope_mono : StrictMono (slope p) := by
  intro i j h
  exact sub_lt_sub_left (one_div_lt_one_div_of_lt (pow_pos rp _)
    (pow_lt_pow_right₀ preal (Nat.add_lt_add_left h _))) _

lemma slope_pos : 0 < slope p j := zero_lt_slope.trans_le (slope_mono.monotone (Nat.zero_le _))

lemma keep_slope : (keep p j : ℝ) / (p : ℝ) ^ (3 + j) = slope p j := by
  have h : (p - 1) * p ^ j + 1 ≤ p ^ (3 + j) := by
    rw [pow_add]
    have h1 := Nat.mul_le_mul_right (p ^ j) (show p ≤ p ^ 3 by
      simpa using Nat.pow_le_pow_right (ppos (p := p)) (show 1 ≤ 3 by decide))
    have h2 : (p - 1) * p ^ j + p ^ j = p * p ^ j := by
      rw [← Nat.succ_mul, show (p - 1).succ = p by have := ppos (p := p); omega]
    have h3 := Nat.one_le_pow j p ppos
    omega
  have hp0 := rp (p := p)
  rw [keep, Nat.cast_sub h, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_sub ppos,
    Nat.cast_pow, Nat.cast_one, slope, pow_add]
  field_simp
  ring

lemma exists_ready (p j s : ℕ) [Fact p.Prime] (hj : 0 < j) :
    ∃ N > s, Ready p j N := by
  have h : 0 < slope p j - slope p (j - 1) :=
    sub_pos.mpr (slope_mono (show j - 1 < j by omega))
  obtain ⟨n, hn⟩ := exists_nat_gt ((2 + (j : ℝ) + slope p j * ((3 + j : ℕ) + j + c p)) /
    (slope p j - slope p (j - 1)))
  rw [div_lt_iff₀ h, mul_comm (n : ℝ)] at hn
  refine ⟨n + s + 3 + j + j, by omega, by omega, hn.le.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show n ≤ n + s + 3 + j + j by omega)) h.le

variable {P Q : K → K} {N : ℕ}
include hp hζ
lemma Progress.step (h : Progress p N j P s Q) (hN : Ready p j N) (hs : N ≤ s) :
    ∃ Q', Progress p N j P (s + 1) Q' := by
  have ht := hN.1
  have hj : j ≤ N := by omega
  have hsj : j < s + 1 := by omega
  have hr : 3 + j < s + 1 - j := by omega
  obtain ⟨T, hT⟩ := exists_balanced hζ hr keep_le
  let W (z : K) := F T (z ^ (p ^ j))
  have hw (z : K) (hz : z ∈ H K p s) : High p (W z) 0 := by
    apply F_stable hp hζ hT.1 (l := s - j) _ (by omega)
    rw [mem_H, ← pow_mul, ← pow_add, Nat.add_sub_of_le (hj.trans hs), mem_H.mp hz]
  refine ⟨fun z ↦ Q z * W z, ?_, ?_, ?_, ?_⟩
  · have h' := h.bound.factor hp hζ (Nat.le_succ s) (Nat.sub_le (s + 1) j) hT.1 (p ^ j)
    rw [hT.size hζ hr, keep_slope] at h'
    exact h'.mono le_rfl (by rw [Nat.cast_succ]; exact le_of_eq (by ring))
  · intro z hz
    unfold W
    rw [mem_H.mp hz, F_one hT.1, mul_one, h.hold _ hz]
  · intro z hz b hb
    exact ((h.old z hz b hb).mul (hw z (H_mono hs hz))).mono (by linarith)
  · intro z hz hz'
    by_cases hzs : z ∈ H K p s
    · exact ((h.fresh z hzs hz').mul (hw z hzs)).mono (by linarith)
    have hd := pow_D (mem_sdiff.mpr ⟨hz, hzs⟩ : z ∈ D K p (s + 1)) hsj
    have he := hT.factor hp hζ hr hd
    rw [keep_slope, Nat.cast_sub hsj.le, Nat.cast_succ] at he
    refine ((h.bound.val _ z hz).mul he).mono ?_
    linear_combination hN.2

lemma progress (h : Bound p N P (-2 - slope p (j - 1) * N)) (hN : Ready p j N) (hs : N ≤ s) :
    ∃ Q, Progress p N j P s Q := by
  induction s, hs using Nat.le_induction with
  | base => exact ⟨P, by simpa using h, fun _ _ ↦ rfl, fun _ _ _ h ↦ h,
      fun _ hz hz' ↦ False.elim (hz' hz)⟩
  | succ s hs ih => exact ih.choose_spec.step hp hζ hN hs

omit hp hζ [CharZero K] [IsUltrametricDist K] in
lemma Progress.final (h : Progress p N j P s Q) :
    Bound p s Q (-2 - slope p j * s) := by
  apply h.bound.mono le_rfl
  have h' := mul_le_mul_of_nonneg_right ((slope_mono (p := p)).monotone (Nat.sub_le j 1))
    (Nat.cast_nonneg (α := ℝ) N)
  linarith
end ScottishTwenty.Fourier
end
