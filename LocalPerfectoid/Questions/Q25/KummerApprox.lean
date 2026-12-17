module
public import LocalPerfectoid.Questions.Q25.KummerPure

/-! # Pure p-th powers and approximate roots at a Gauss valuation -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Stable.Kummer

open Finset MvPolynomial IsUltrametricDist

variable {σ C F : Type} [NontriviallyNormedField C] [NontriviallyNormedField F]
    {φ : MvPolynomial σ C →+* F}

local notation "T" => MvPolynomial σ C
local notation "N" => σ →₀ ℕ

theorem Gauss.mono (G : Gauss φ) (d : N) (a : C) : ‖φ (monomial d a)‖ = ‖a‖ := by
  classical
  obtain ⟨u, hu⟩ := G.exists_coeff (monomial d a)
  apply le_antisymm
  · rw [← hu, coeff_monomial]
    split
    · exact le_rfl
    · rw [norm_zero]; exact norm_nonneg _
  · simpa only [coeff_monomial, ite_true] using G.coeff_le (monomial d a) d

variable [IsUltrametricDist F]

def Near (ε : ℝ) (x y : F) := ‖x - y‖ ≤ ε * ‖x‖

namespace Near
variable {ε : ℝ} {x y z u v : F}

theorem norm (h : Near ε x y) (hε : ε < 1) : ‖y‖ = ‖x‖ := by
  by_cases hx : x = 0
  · have hy := h
    simp [Near, hx] at hy
    simp [hx, hy]
  exact left_norm (h.trans_lt (mul_lt_of_lt_one_left (norm_pos_iff.mpr hx) hε))

theorem symm (h : Near ε x y) (hε : ε < 1) : Near ε y x := by
  unfold Near
  rwa [h.norm hε, norm_sub_rev]

theorem trans (h : Near ε x y) (k : Near ε y z) (hε : ε < 1) : Near ε x z := by
  exact (sub_trans (y := y)).trans (max_le h (k.trans_eq (by rw [h.norm hε])))

theorem mul (h : Near ε x y) (k : Near ε u v) (hε : ε < 1) : Near ε (x * u) (y * v) := by
  unfold Near
  apply (sub_trans (y := y * u)).trans
  rw [← sub_mul, ← mul_sub, norm_mul, norm_mul, norm_mul, h.norm hε]
  exact max_le ((mul_le_mul_of_nonneg_right h (norm_nonneg u)).trans_eq (by ring))
    ((mul_le_mul_of_nonneg_left k (norm_nonneg x)).trans_eq (by ring))

theorem div (h : Near ε x y) (k : Near ε u v) (hε : ε < 1) : Near ε (x / u) (y / v) := by
  by_cases hu : u = 0
  · have hv : v = 0 := norm_eq_zero.mp (by rw [k.norm hε, hu, norm_zero])
    simp [Near, hu, hv]
  have hv : v ≠ 0 := norm_ne_zero_iff.mp (by rw [k.norm hε]; exact norm_ne_zero_iff.mpr hu)
  unfold Near
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr (mul_ne_zero hu hv))
  have hx : x / u * (u * v) = x * v := by rw [← mul_assoc, div_mul_cancel₀ _ hu]
  have hy : y / v * (u * v) = y * u := by rw [mul_comm u v, ← mul_assoc, div_mul_cancel₀ _ hv]
  rw [← norm_mul, sub_mul, hx, hy, mul_assoc, ← norm_mul, hx]
  exact h.mul (k.symm hε) hε

theorem pow (h : Near ε x y) (hε : ε < 1) (hε' : 0 ≤ ε) (n : ℕ) : Near ε (x ^ n) (y ^ n) := by
  induction n with
  | zero => simp [Near, hε']
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h hε
end Near

variable (p : ℕ) [hp : Fact p.Prime]

local notation "P" => ‖(p : F)‖
local notation "H" => pureField p φ

def digits (p : ℕ) (f : T) : T :=
  ∑ d ∈ f.support, (monomial d (f.coeff d)) ^ p

omit hp in
theorem digits_pure (f : T) : Pure p (digits p f) := by
  have aux (s : Finset N) : Pure p (∑ d ∈ s, (monomial d (f.coeff d)) ^ p) := by
    classical
    induction s using Finset.induction_on with
    | empty => rw [sum_empty]; exact pure_zero
    | insert i s hi ih =>
      rw [sum_insert hi, monomial_pow]
      exact (pure_monomial _ _).add ih
  exact aux _

theorem digits_coeff (f : T) (v : N) : (digits p f).coeff (p • v) = (f.coeff v) ^ p := by
  classical
  rw [digits, coeff_sum]
  have he (d : N) : p • d = p • v ↔ d = v := by
    constructor
    · intro h
      ext i
      have hi := DFunLike.congr_fun h i
      simp only [Finsupp.smul_apply, smul_eq_mul] at hi
      exact Nat.eq_of_mul_eq_mul_left hp.out.pos hi
    · rintro rfl; rfl
  simp only [monomial_pow, coeff_monomial, he, Finset.sum_ite_eq']
  split
  · rfl
  · rename_i h; rw [notMem_support_iff.mp h, zero_pow hp.out.ne_zero]

theorem Gauss.digits (G : Gauss φ) (f : T) :
    Near P ((φ f) ^ p) (φ (Kummer.digits p f)) := by
  have h := frob_sum p f.support (fun d ↦ φ (monomial d (f.coeff d))) (norm_nonneg (φ f))
    (fun d _ ↦ by rw [G.mono]; exact G.coeff_le _ _)
  have he : (∑ d ∈ f.support, φ (monomial d (f.coeff d))) = φ f := by
    rw [← map_sum, ← f.as_sum]
  unfold Near Kummer.digits
  rw [he] at h
  simp only [map_sum, map_pow, norm_pow]
  exact h

theorem Gauss.polyRoot [IsAlgClosed C] (G : Gauss φ) (f : T)
    (hf : Pure p f) : ∃ y : F, Near P (φ f) (y ^ p) := by
  classical
  have aux (u : N) (hu : u ∈ f.support) : ∃ x : F, x ^ p = φ (monomial u (f.coeff u)) := by
    obtain ⟨t, ht⟩ := hf u hu
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (f.coeff u) hp.out.pos
    exact ⟨φ (monomial t a), by rw [← map_pow, monomial_pow, ha, ← ht]⟩
  choose! x hx using aux
  let y := ∑ i ∈ f.support, x i
  refine ⟨y, ?_⟩
  have he : (∑ i ∈ f.support, (x i) ^ p) = φ f := by
    calc
      _ = ∑ i ∈ f.support, φ (monomial i (f.coeff i)) := sum_congr rfl hx
      _ = _ := by rw [← map_sum, ← f.as_sum]
  obtain ⟨α, hα, hαp⟩ : ∃ α : ℝ, 0 ≤ α ∧ α ^ p = ‖φ f‖ := by
    exact ⟨‖φ f‖ ^ (p : ℝ)⁻¹, Real.rpow_nonneg (norm_nonneg _) _,
      Real.rpow_inv_natCast_pow (norm_nonneg _) hp.out.ne_zero⟩
  have hb (i : N) (hi : i ∈ f.support) : ‖x i‖ ≤ α := by
    apply le_of_not_gt
    intro h
    have hv := pow_lt_pow_left₀ h hα hp.out.ne_zero
    rw [hαp, ← norm_pow, hx i hi, G.mono] at hv
    exact hv.not_ge (G.coeff_le f i)
  unfold Near
  rw [norm_sub_rev]
  simpa only [he, hαp] using frob_sum p f.support x hα hb

theorem Gauss.root [IsAlgClosed C] (G : Gauss φ) (hp1 : P < 1)
    (a : H) : ∃ y : F, Near P (a : F) (y ^ p) := by
  obtain ⟨d, n, hd, hn, hd₀, he⟩ := a.property
  obtain ⟨u, hu⟩ := G.polyRoot p n hn
  obtain ⟨v, hv⟩ := G.polyRoot p d hd
  refine ⟨u / v, ?_⟩
  rw [div_pow, show (a : F) = φ n / φ d by rw [← he, mul_div_cancel_left₀ _ hd₀]]
  exact hu.div hv hp1

theorem Gauss.purePow (G : Gauss φ) (hp0 : 0 < P) (hp1 : P < 1)
    (a : F) : ∃ x : H, Near P (a ^ p) (x : F) := by
  by_cases ha : a = 0
  · exact ⟨0, by simp [Near, ha, zero_pow hp.out.ne_zero]⟩
  obtain ⟨d, n, hd, hn⟩ := G.approx a _ (mul_pos hp0 (norm_pos_iff.mpr ha))
  have hd₀ := norm_ne_zero_iff.mp (hd.trans_ne one_ne_zero)
  have ha' : Near P a (φ n / φ d) := by
    unfold Near
    rw [← mul_one ‖a - _‖, ← hd, ← norm_mul, sub_mul, div_mul_cancel₀ _ hd₀, mul_comm]
    exact hn
  refine ⟨⟨φ (Kummer.digits p n) / φ (Kummer.digits p d),
    (pureField p φ).div_mem (digits_pure p n).mem (digits_pure p d).mem⟩, ?_⟩
  apply (ha'.pow hp1 hp0.le p).trans _ hp1
  rw [div_pow]
  exact (G.digits p n).div (G.digits p d) hp1

end ScottishTwentyFive.Eventual.Stable.Kummer
end
