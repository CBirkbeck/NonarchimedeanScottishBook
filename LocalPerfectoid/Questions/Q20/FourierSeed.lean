module
public import LocalPerfectoid.Questions.Q20.FourierFactors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Starting polynomials for the quantitative Fourier construction -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Fourier

open Finset Polynomial
open scoped Classical

variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
  {p : ℕ} [Fact p.Prime] (hp : ‖(p : K)‖ < 1)
  (hζ : ∀ s : ℕ, ∃ ξ : K, IsPrimitiveRoot ξ (p ^ s))
  {x y : K} {b d : ℝ} {r s l q j : ℕ} {S : Finset K}

def slope (p j : ℕ) : ℝ := 1 - 1 / (p : ℝ) ^ 2 + 1 / (p : ℝ) ^ 3 - 1 / (p : ℝ) ^ (3 + j)
def gain (p : ℕ) : ℝ := c p - a p 3

structure Seed (p : ℕ) (ξ : K) (s : ℕ) (P : K → K) : Prop where
  bound : Bound p s P (-2 - slope p 0 * (s - 2))
  one : P 1 = -1
  target : High p (P ξ - 1) (gain p)
  other : ∀ z ∈ H K p s, z ≠ 1 → z ≠ ξ → High p (P z) (gain p)
  above : ∀ l > s, ∀ z ∈ D K p l, High p (P z)
    (-2 + c p - slope p 0 * (s - 2) + a p l * (slope p 0 * (p : ℝ) ^ s - 1))

lemma rp : 0 < (p : ℝ) := zero_lt_one.trans preal
lemma a_one : a p 1 = c p := by rw [a, pow_one, mul_div_cancel_right₀ _ rp.ne']
lemma gain_gt : 1 / (p : ℝ) < gain p := by
  have h₁ : (p : ℝ) - 1 ≠ 0 := (sub_pos.mpr preal).ne'
  have h₂ := rp (p := p)
  have h : gain p = 1 / (p : ℝ) + 1 / (p : ℝ) ^ 2 := by
    rw [gain, a, c]
    field_simp
    ring
  rw [h]
  exact lt_add_of_pos_right _ (by positivity)

omit [Fact p.Prime] in
lemma slope_zero : slope p 0 = 1 - 1 / (p : ℝ) ^ 2 := by simp [slope]

lemma zero_lt_slope : 0 < slope p 0 := by
  rw [slope_zero]
  apply sub_pos.mpr
  rw [div_lt_iff₀ (pow_pos rp _), one_mul]
  exact one_lt_pow₀ preal (by decide)

variable {P : K → K} {ξ : K}
include hp hζ
omit [IsUltrametricDist K] in
lemma bound_X (s : ℕ) : Bound p s (fun z : K ↦ z) 0 where
  val _ _ hz := .inr (H_v hz).ge
  fourier r m := by simpa [pow_succ] using sum_power hp hζ r (m + 1)
  mem _ _ _ hz := hz

lemma bound_prod (s : ℕ) (hS : S ⊆ H K p s) :
    Bound p s (fun z ↦ z * ∏ y ∈ S, (z - y)) 0 := by
  induction S using Finset.induction_on with
  | empty => simpa using bound_X hp hζ s
  | @insert y S hy ih =>
    have h := (ih (fun _ hz ↦ hS (mem_insert_of_mem hz))).sub hp 1 (hS (mem_insert_self _ _))
    convert h using 1
    funext z
    rw [prod_insert hy, pow_one]
    ring

omit hp [CharZero K] [IsUltrametricDist K] in
lemma prod_diff (hx : x ∈ H K p r) :
    x * (∏ z ∈ (H K p r).erase x, (x - z)) = (p : K) ^ r := by
  have h := Polynomial.X_pow_sub_one_eq_prod (pow_pos ppos r) (hζ r).choose_spec
  change X ^ (p ^ r) - (1 : K[X]) = ∏ y ∈ H K p r, (X - C y) at h
  rw [← mul_prod_erase _ _ hx] at h
  have h' := congrArg (fun f ↦ eval x (derivative f)) h
  simp only [derivative_sub, derivative_X_pow, derivative_one, sub_zero, derivative_mul,
    derivative_X, derivative_C, one_mul, eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self,
    zero_mul, add_zero, eval_pow, eval_prod, Nat.cast_pow] at h'
  rw [← h', mul_left_comm, ← pow_succ', Nat.sub_add_cancel (pow_pos ppos _), mem_H.mp hx, mul_one]

lemma seed_two (hξ : ξ ∈ D K p 1) : ∃ P, Seed p ξ 2 P := by
  let S := ((H K p 2).erase 1).erase ξ
  let d := (ξ - 1) / (p : K) ^ 2
  let P (z : K) := z * (∏ y ∈ S, (z - y)) * d
  have hne := D_ne hξ
  have hξ' := H_mono (by decide : 1 ≤ 2) (D_H hξ)
  have hξ'' := mem_erase.mpr ⟨hne, hξ'⟩
  have hS : S ⊆ H K p 2 := (erase_subset _ _).trans (erase_subset _ _)
  have hpc : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr ppos.ne'
  have hv : v p d = c p - 2 := by
    rw [v_div (sub_ne_zero.mpr hne) (pow_ne_zero 2 hpc), v_pow, v_p hp, v_sub_comm,
        v_D hp hζ hξ, a_one]
    norm_num
  refine ⟨P, ?_, ?_, ?_, ?_, ?_⟩
  · have hd : High p d (-2) := .inr (by rw [hv]; linarith [cpos (p := p)])
    have h := (bound_prod hp hζ 2 hS).const_mul hd (fun E he ↦
      E.div_mem (E.sub_mem (he _ hξ') E.one_mem) (E.pow_mem (natCast_mem E p) _))
    exact h.mono le_rfl (by norm_num)
  · have h := prod_diff hζ (H_one (K := K) (p := p) (r := 2))
    rw [← mul_prod_erase _ _ hξ''] at h
    unfold P d S
    field_simp
    linear_combination -h
  · left
    have h := prod_diff hζ hξ'
    rw [← mul_prod_erase _ _ (mem_erase.mpr ⟨hne.symm, H_one⟩), erase_right_comm] at h
    apply sub_eq_zero.mpr
    unfold P d S
    field_simp
    linear_combination h
  · intro z hz hz₁ hzξ
    have hz' : z ∈ S := mem_erase.mpr ⟨hzξ, mem_erase.mpr ⟨hz₁, hz⟩⟩
    left
    unfold P
    rw [prod_eq_zero hz' (by rw [sub_self]), mul_zero, zero_mul]
  · intro l hl z hz
    have hCard : (#S : ℝ) = (p : ℝ) ^ 2 - 2 := by
      have e := card_erase_add_one hξ''
      have f := card_erase_add_one (H_one (K := K) (p := p) (r := 2))
      rw [card_H hζ] at f
      have h': #S + 2 = p ^ 2 := by unfold S; omega
      have he := congrArg Nat.cast (α := ℕ) (β := ℝ) h'
      push_cast at he
      linarith
    have ht : High p (∏ y ∈ S, (z - y)) (#S * a p l) := by
      by_cases h : z ∈ S
      · exact .inl (prod_eq_zero h (by rw [sub_self]))
      right
      rw [v_prod S (fun y ↦ z - y) (fun y hy ↦ sub_ne_zero.mpr (fun he ↦ h (he ▸ hy))),
          sum_congr rfl (g := fun _ ↦ a p l) (fun y hy ↦ v_gap hp hζ hz (hS hy) hl),
          sum_const, nsmul_eq_mul]
    have h := (show High p z 0 from .inr (H_v (D_H hz)).ge).mul ht
    refine (h.mul (show High p d (c p - 2) from .inr hv.ge)).mono ?_
    rw [hCard, slope_zero, Nat.cast_ofNat]
    have h0 := rp (p := p)
    apply le_of_eq
    field_simp
    ring

lemma Seed.step (hξ : ξ ∈ D K p 1) (hs : 2 ≤ s) (h : Seed p ξ s P) :
    ∃ Q, Seed p ξ (s + 1) Q := by
  have h' : 2 < s + 1 := by omega
  obtain ⟨T, hT⟩ := exists_balanced hζ h' (Nat.one_le_pow _ _ ppos)
  let S := D K p (s + 1) \ T
  have hS := hT.compl hζ h'
  have hc : (#S : ℝ) * a p (s + 1) = slope p 0 := by
    rw [hS.size hζ h', Nat.cast_sub (Nat.one_le_pow _ _ ppos), Nat.cast_one, Nat.cast_pow,
      slope_zero]
    have h0 := rp (p := p)
    field_simp
  have hk : (#S : ℝ) = slope p 0 * ((p : ℝ) ^ (s + 1) - (p : ℝ) ^ s) := by
    apply mul_right_cancel₀ (apos (p := p) (r := s + 1)).ne'
    rw [hc, a, c, pow_succ]
    have h0 := rp (p := p)
    have h1 : (p : ℝ) - 1 ≠ 0 := (sub_pos.mpr preal).ne'
    field_simp
  refine ⟨fun z ↦ P z * F S z, ?_, ?_, ?_, ?_, ?_⟩
  · have ht := h.bound.factor hp hζ (Nat.le_succ s) le_rfl hS.1 1
    simp only [pow_one] at ht
    exact ht.mono le_rfl (by push_cast; linarith)
  · rw [h.one, F_one hS.1, mul_one]
  · have hu := F_close hp hζ hS.1 hξ (by omega)
    rw [a_one] at hu
    have hl : a p (s + 1) ≤ a p 3 := by
      rcases (show 3 ≤ s + 1 by omega).eq_or_lt with he | he
      · rw [he]
      exact (a_decr he).le
    have hv := h.target.mul (F_stable hp hζ hS.1 (D_H hξ) (by omega))
    rw [add_zero] at hv
    rw [show P ξ * F S ξ - 1 = (P ξ - 1) * F S ξ + (F S ξ - 1) by ring]
    exact hv.add hp (hu.mono (sub_le_sub_left hl _))
  · intro z hz hz₁ hzξ
    by_cases hzs : z ∈ H K p s
    · exact ((h.other z hzs hz₁ hzξ).mul
        (F_stable hp hζ hS.1 hzs (Nat.lt_succ_self _))).mono (by linarith)
    have hd : z ∈ D K p (s + 1) := mem_sdiff.mpr ⟨hz, hzs⟩
    refine ((h.above _ (Nat.lt_succ_self s) z hd).mul
      (hT.factor_improved hp hζ h' hd)).mono ?_
    have hl : a p (s + 1) ≤ a p 3 := by
      rcases (show 3 ≤ s + 1 by omega).eq_or_lt with he | he
      · rw [he]
      exact (a_decr he).le
    have he : a p (s + 1) * (p : ℝ) ^ s = c p := by
      rw [a, pow_succ]; have := rp (p := p); field_simp
    rw [gain, slope_zero, Nat.cast_succ, Nat.cast_ofNat]
    linear_combination hl - (1 - 1 / (p : ℝ) ^ 2) * he
  · intro l hl z hz
    have hv : High p (F S z) (#S * (a p l - a p (s + 1))) :=
      .inr (F_above hp hζ hS.1 hz hl).ge
    refine ((h.above l (by omega) z hz).mul hv).mono ?_
    rw [mul_sub (↑(#S) : ℝ), hc, hk, Nat.cast_succ]
    exact le_of_eq (by ring)

lemma seed (hξ : ξ ∈ D K p 1) (hs : 2 ≤ s) : ∃ P, Seed p ξ s P := by
  induction s, hs using Nat.le_induction with
  | base => exact seed_two hp hζ hξ
  | succ s hs ih => exact ih.choose_spec.step hp hζ hξ hs

end ScottishTwenty.Fourier
end
