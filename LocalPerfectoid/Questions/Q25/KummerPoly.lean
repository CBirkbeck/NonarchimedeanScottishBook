module
public import LocalPerfectoid.Questions.Q25.KummerApprox
public import LocalPerfectoid.Questions.Q25.SolvePoly

/-! # Solving the projected polynomial system with norm control -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Stable.Kummer

open Finset MvPolynomial IsUltrametricDist

variable {σ C F : Type} [NontriviallyNormedField C] [NontriviallyNormedField F]
    {φ : MvPolynomial σ C →+* F}

local notation "T" => MvPolynomial σ C
local notation "N" => σ →₀ ℕ

theorem Gauss.common (G : Gauss φ) {I : Type} [Fintype I] (a : I → F)
    {ε : ℝ} (he : 0 < ε) :
    ∃ d : T, ∃ b : I → T, ‖φ d‖ = 1 ∧ ∀ i, ‖φ d * a i - φ (b i)‖ ≤ ε := by
  classical
  choose D A hD hA using fun i ↦ G.approx (a i) _ he
  have hn (s : Finset I) : ‖φ (∏ i ∈ s, D i)‖ = 1 := by
    rw [map_prod, norm_prod]
    simp [hD]
  refine ⟨∏ i, D i, fun i ↦ (∏ j ∈ univ.erase i, D j) * A i, hn _, fun i ↦ ?_⟩
  rw [← prod_erase_mul _ _ (mem_univ i), map_mul, map_mul, mul_assoc, ← mul_sub, norm_mul, hn,
    one_mul]
  exact hA i

variable [Fintype σ] [DecidableEq σ] [IsAlgClosed C] [IsUltrametricDist F]
    {I : Type} [Fintype I] (p : ℕ) [hp : Fact p.Prime]

local notation "P" => ‖(p : F)‖

theorem Gauss.solve (G : Gauss φ) {α : ℝ} (hα : 0 < α) (hαp : P ≤ α ^ (p - 1))
    (d : T) (r : I → T) (m : I → I → T) (hd : ‖φ d‖ = 1)
    (hr : ∀ i, ‖φ (r i)‖ ≤ α ^ p) (hm : ∀ i j, ‖φ (m i j)‖ ≤ 1) :
    ∃ w : I → T, (∀ i, ‖φ (w i)‖ ≤ α) ∧ ∀ i,
      (∑ j, (φ d) ^ (p - 2) * φ (m i j) * (φ (r j) - (p : F) * φ (w j))) -
      φ (Kummer.digits p (w i)) ∈ mixed p φ := by
  classical
  obtain ⟨w, hw⟩ := solve_poly d r m p hp.out.two_le
  let f (i : I) : T := ∑ j, d ^ (p - 2) * m i j * (r j - (p : T) * w j)
  have hoff (i : I) : Off p (f i - Kummer.digits p (w i)) := by
    intro v
    simp [digits_coeff, f, hw]
  refine ⟨w, ?_, fun i ↦ ?_⟩
  · intro i
    obtain ⟨k, _, hk⟩ := univ.exists_max_image (fun j ↦ ‖φ (w j)‖) ⟨i, mem_univ _⟩
    apply (hk i (mem_univ _)).trans
    by_contra! h
    obtain ⟨v, hv⟩ := G.exists_coeff (w k)
    have h₀ : 0 < ‖φ (w k)‖ := hα.trans h
    have h₁ : ‖φ (w k)‖ ^ p ≤ ‖φ (f k)‖ := by
      rw [← hv, ← norm_pow, hw]
      exact G.coeff_le (f k) _
    have h₂ : P * ‖φ (w k)‖ < ‖φ (w k)‖ ^ p := by
      have hp' := hp.out.one_lt
      exact (mul_lt_mul_of_pos_right
        (hαp.trans_lt (pow_lt_pow_left₀ h hα.le (show p - 1 ≠ 0 by omega))) h₀).trans_eq
          (by rw [← pow_succ, Nat.sub_add_cancel hp.out.pos])
    apply h₁.not_gt
    apply lt_of_le_of_lt _ (max_lt (pow_lt_pow_left₀ h hα.le hp.out.ne_zero) h₂)
    simp only [f, map_sum, map_mul, map_pow, map_sub, map_natCast]
    apply sum_bounds _ _ (le_max_of_le_left (by positivity))
    intro j _
    rw [norm_mul, norm_mul, norm_pow, hd, one_pow, one_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) (hm _ _)).trans
    apply (norm_sub _ _).trans
    rw [norm_mul]
    exact max_le_max (hr j) (mul_le_mul_of_nonneg_left (hk j (mem_univ _)) (norm_nonneg _))
  · simpa only [f, map_sub, map_sum, map_mul, map_pow, map_natCast] using (hoff i).mem (φ := φ)

omit [Fintype σ] [DecidableEq σ] [IsAlgClosed C] in
theorem close_norm {x y : F} {r : ℝ} (hx : ‖x‖ ≤ r) (h : ‖x - y‖ ≤ r) : ‖y‖ ≤ r := by
  have t := norm_sub x (x - y)
  rw [sub_sub_cancel] at t
  exact t.trans (max_le hx h)

omit [Fintype σ] [DecidableEq σ] [IsAlgClosed C] in
theorem close_mul {x y a b : F} {ε : ℝ} (hy : ‖y‖ ≤ 1) (ha : ‖a‖ ≤ 1)
    (h : ‖x - y‖ ≤ ε) (h' : ‖a - b‖ ≤ ε) : ‖x * a - y * b‖ ≤ ε := by
  apply (sub_trans (y := y * a)).trans
  rw [← sub_mul, ← mul_sub, norm_mul, norm_mul]
  exact max_le ((mul_le_of_le_one_right (norm_nonneg _) ha).trans h)
    ((mul_le_of_le_one_left (norm_nonneg _) hy).trans h')

theorem Gauss.system (G : Gauss φ) (hp0 : 0 < P) (hp1 : P < 1)
    {α : ℝ} (hα : 0 < α) (hα₁ : α < 1) (hαp : P ≤ α ^ (p - 1))
    (r : I → F) (m : I → I → F) (hr : ∀ i, ‖r i‖ ≤ α ^ p) (hm : ∀ i j, ‖m i j‖ ≤ 1) :
    ∃ b : I → F, (∀ i, ‖b i‖ ≤ α) ∧ ∀ i, ∃ z ∈ mixed p φ,
      ‖(∑ j, m i j * (r j - (p : F) * b j)) - (b i) ^ p - z‖ ≤ P * α ^ p := by
  classical
  let ε := P * α ^ p
  have he : 0 < ε := mul_pos hp0 (pow_pos hα _)
  have he' : ε ≤ α ^ p := mul_le_of_le_one_left (pow_pos hα _).le hp1.le
  have hap : α ^ p ≤ 1 := pow_le_one₀ hα.le hα₁.le
  obtain ⟨d, a, hd, ha⟩ := G.common (Sum.elim r (Function.uncurry m)) he
  let R (i : I) := a (.inl i)
  let M (i j : I) := a (.inr (i, j))
  have hR (i : I) : ‖φ d * r i - φ (R i)‖ ≤ ε := ha (.inl i)
  have hM (i j : I) : ‖φ d * m i j - φ (M i j)‖ ≤ ε := ha (.inr (i, j))
  have hR' (i : I) : ‖φ (R i)‖ ≤ α ^ p :=
    close_norm (by rw [norm_mul, hd, one_mul]; exact hr i) ((hR i).trans he')
  have hM' (i j : I) : ‖φ (M i j)‖ ≤ 1 :=
    close_norm (by rw [norm_mul, hd, one_mul]; exact hm i j) ((hM i j).trans (he'.trans hap))
  obtain ⟨w, hw, hf⟩ := G.solve p hα hαp d R M hd hR' hM'
  let b (i : I) := φ (w i) / φ d
  have hb (i : I) : ‖b i‖ ≤ α := by unfold b; rw [norm_div, hd, div_one]; exact hw i
  have hd₀ := norm_ne_zero_iff.mp (hd.trans_ne one_ne_zero)
  have hw' (i : I) : φ d * b i = φ (w i) := mul_div_cancel₀ _ hd₀
  let q := φ (Kummer.digits p d)
  have hq : ‖q‖ = 1 := ((G.digits p d).norm hp1).trans (by rw [norm_pow, hd, one_pow])
  have hq₀ := norm_ne_zero_iff.mp (hq.trans_ne one_ne_zero)
  have hq' : ‖q - (φ d) ^ p‖ ≤ P := by
    rw [norm_sub_rev]
    exact (G.digits p d).trans_eq (by rw [norm_pow, hd, one_pow, mul_one])
  let u (i : I) := r i - (p : F) * b i
  have hu (i : I) : ‖u i‖ ≤ α ^ p := by
    apply (norm_sub _ _).trans
    rw [norm_mul]
    exact max_le (hr _) ((mul_le_mul hαp (hb _) (norm_nonneg _) (by positivity)).trans_eq
      (by rw [← pow_succ, Nat.sub_add_cancel hp.out.pos]))
  let v (i : I) := ∑ j, m i j * u j
  let y (i : I) := ∑ j, (φ d) ^ (p - 2) * φ (M i j) * (φ (R j) - (p : F) * φ (w j))

  have hv (i : I) : ‖v i‖ ≤ α ^ p := by
    apply sum_bounds _ _ (pow_pos hα _).le
    intro j _
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hm _ _)).trans (hu _)
  have hv' (i : I) : ‖q * v i - y i‖ ≤ ε := by
    apply (sub_trans (y := (φ d) ^ p * v i)).trans
    refine max_le ?_ ?_
    · rw [← sub_mul, norm_mul]
      exact mul_le_mul hq' (hv _) (norm_nonneg _) hp0.le
    · unfold v y
      rw [mul_sum, ← sum_sub_distrib]
      apply sum_bounds _ _ he.le
      intro j _
      have heq : (φ d) ^ p * (m i j * u j) =
          (φ d) ^ (p - 2) * ((φ d * m i j) * (φ d * u j)) := by
        calc
          _ = (φ d) ^ (p - 2 + 2) * (m i j * u j) := by rw [Nat.sub_add_cancel hp.out.two_le]
          _ = _ := by rw [pow_add]; ring
      rw [heq, mul_assoc ((φ d) ^ (p - 2)) (φ (M i j)), ← mul_sub, norm_mul, norm_pow, hd, one_pow,
        one_mul]
      apply close_mul (hM' i j) (by rw [norm_mul, hd, one_mul]; exact (hu _).trans hap) (hM i j)
      unfold u
      rw [mul_sub, mul_left_comm (φ d) (p : F), hw', sub_sub_sub_cancel_right]
      exact hR j
  have hw'' (i : I) : ‖q * (b i) ^ p - φ (Kummer.digits p (w i))‖ ≤ ε := by
    apply (sub_trans (y := (φ d) ^ p * (b i) ^ p)).trans
    rw [← sub_mul, norm_mul, norm_pow, ← mul_pow, hw']
    exact max_le (mul_le_mul hq' (pow_le_pow_left₀ (norm_nonneg _) (hb _) p) (by positivity) hp0.le)
      (le_trans (G.digits p (w i)) (mul_le_mul_of_nonneg_left
        (by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hw _) p) hp0.le))
  refine ⟨b, hb, fun i ↦ ⟨q⁻¹ * (y i - φ (Kummer.digits p (w i))), ?_, ?_⟩⟩
  · exact mixed_mul ((pureField p φ).inv_mem (digits_pure p d).mem) (hf i)
  · change ‖v i - (b i) ^ p - q⁻¹ * (y i - φ (Kummer.digits p (w i)))‖ ≤ ε
    rw [← one_mul ‖v i - (b i) ^ p - q⁻¹ * (y i - φ (Kummer.digits p (w i)))‖, ← hq, ← norm_mul,
      mul_sub, mul_inv_cancel_left₀ hq₀, mul_sub, sub_sub_sub_comm]
    exact (norm_sub _ _).trans (max_le (hv' i) (hw'' i))

end ScottishTwentyFive.Eventual.Stable.Kummer
end
