module
public import LocalPerfectoid.Questions.Q25.KummerSplit
public import LocalPerfectoid.Questions.Q25.MatrixLeft

/-! # A norm-preserving matrix of approximate Frobenius coordinates -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Stable.Kummer

open Finset MvPolynomial IsUltrametricDist

variable {σ C F : Type} [NontriviallyNormedField C] [NontriviallyNormedField F]
    {φ : MvPolynomial σ C →+* F}

local notation "T" => MvPolynomial σ C
local notation "N" => σ →₀ ℕ
variable [Fintype σ] [DecidableEq σ] [IsUltrametricDist F]
    {I : Type} [Fintype I]
    {E : Type} [NontriviallyNormedField E] [IsUltrametricDist E] [NormedAlgebra F E]
    (p : ℕ) [hp : Fact p.Prime]

local notation "P" => ‖(p : F)‖
local notation "H" => pureField p φ
local notation "J" => σ → Fin p

theorem sum_coords (e : I → E) (he : ∀ i, ‖e i‖ = 1)
    (c : I → E →ₗ[F] F) (hc : ∀ i x, ‖c i x‖ ≤ ‖x‖)
    (A : I → I × J → H)
    (hA : ∀ k j, ‖c j ((e k) ^ p) - ∑ l, ((A k (j, l)) : F) * mon p φ l‖ ≤ P)
    (a : I → F) (x : I → H) (hx : ∀ i, Near P ((a i) ^ p) (x i : F))
    (hp1 : P < 1) {α : ℝ} (hα : 0 ≤ α) (ha : ∀ i, ‖a i‖ ≤ α) (j : I) :
    ‖c j ((∑ i, a i • e i) ^ p) -
      ∑ l, (↑(∑ i, x i * A i (j, l)) : F) * mon p φ l‖ ≤ P * α ^ p := by
  have hu (i : I) (_ : i ∈ univ) : ‖a i • e i‖ ≤ α := by
    rw [norm_smul, he, mul_one]; exact ha i
  have hf := frob_sum p univ (fun i ↦ a i • e i) hα hu
  rw [map_prime F E p] at hf
  apply (sub_trans (y := c j (∑ i, (a i • e i) ^ p))).trans
  refine max_le (by rw [← map_sub]; exact (hc _ _).trans hf) ?_
  simp only [map_sum, AddSubmonoidClass.coe_finsetSum, sum_mul]
  rw [sum_comm (f := fun l i ↦ (↑(x i * A i (j, l)) : F) * mon p φ l), ← sum_sub_distrib]
  apply sum_bounds _ _ (by positivity)
  intro i _
  have ha' : ‖(a i) ^ p‖ ≤ α ^ p := by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (ha i) _
  have hn : ‖(x i : F)‖ ≤ α ^ p := ((hx i).norm hp1).le.trans ha'
  have he' : ‖c j ((e i) ^ p)‖ ≤ 1 := (hc _ _).trans_eq (by rw [norm_pow, he, one_pow])
  have hpw : (a i • e i) ^ p = (a i) ^ p • ((e i) ^ p) := by
    rw [Algebra.smul_def, Algebra.smul_def, mul_pow, map_pow]
  rw [hpw, map_smul, smul_eq_mul]
  simp only [Subfield.coe_mul, mul_assoc, ← mul_sum]
  apply (sub_trans (y := (x i : F) * c j ((e i) ^ p))).trans
  rw [← sub_mul, ← mul_sub, norm_mul, norm_mul]
  exact max_le (((mul_le_of_le_one_right (norm_nonneg _) he').trans
    (show ‖(a i) ^ p - (x i : F)‖ ≤ P * ‖(a i) ^ p‖ from hx i)).trans
    (mul_le_mul_of_nonneg_left ha' (norm_nonneg _)))
    (by rw [mul_comm]; exact mul_le_mul (hA i j) hn (norm_nonneg _) (norm_nonneg _))

omit [IsUltrametricDist F] in
theorem coords_bound (e : I → E) (he : ∀ i, ‖e i‖ = 1)
    (c : I → E →ₗ[F] F) (hc : ∀ x : E, ∑ i, c i x • e i = x)
    (x : E) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i, ‖c i x‖ ≤ r) : ‖x‖ ≤ r := by
  nth_rw 1 [← hc x]
  apply sum_bounds _ _ hr
  intro i _
  rw [norm_smul, he, mul_one]
  exact h i

theorem orthogonal [IsAlgClosed C] (G : Gauss φ) (hp1 : P < 1)
    (e : I → E) (he : ∀ i, ‖e i‖ = 1)
    (c : I → E →ₗ[F] F) (hc : ∀ i x, ‖c i x‖ ≤ ‖x‖)
    (hc₁ : ∀ a : I → F, ∀ i, c i (∑ j, a j • e j) = a i)
    (hc₂ : ∀ x : E, ∑ i, c i x • e i = x)
    (A : I → I × J → H)
    (hA : ∀ k j, ‖c j ((e k) ^ p) - ∑ l, ((A k (j, l)) : F) * mon p φ l‖ ≤ P)
    (x : I → H) (i : I) : ‖x i‖ ≤ ‖∑ k, x k • A k‖ := by
  classical
  choose a ha using fun k ↦ G.root p hp1 (x k)
  have hx (k : I) : Near P ((a k) ^ p) (x k : F) := (ha k).symm hp1
  let y := ∑ i, a i • e i
  have hy (k : I) : ‖a k‖ ≤ ‖y‖ := by
    rw [← hc₁ a k]
    exact hc _ _
  let r := ‖∑ k, x k • A k‖
  have hr : 0 ≤ r := norm_nonneg _
  have hu : ‖y ^ p‖ ≤ max r (P * ‖y‖ ^ p) := by
    apply coords_bound e he c hc₂ _ (le_max_of_le_left hr)
    intro j
    have hs := sum_coords p e he c hc A hA a x hx hp1 (norm_nonneg y) hy j
    have hsum := norm_add_le_max
      (c j (y ^ p) - ∑ l, (↑(∑ i, x i * A i (j, l)) : F) * mon p φ l)
      (∑ l, (↑(∑ i, x i * A i (j, l)) : F) * mon p φ l)
    rw [sub_add_cancel] at hsum
    apply hsum.trans
    rw [max_comm]
    refine max_le_max ?_ hs
    apply sum_bounds _ _ hr
    intro l _
    rw [norm_mul, G.mon_norm, mul_one]
    have h := norm_le_pi_norm (∑ k, x k • A k) (j, l)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    exact h
  rw [norm_pow] at hu
  have hineq : ‖y‖ ^ p ≤ r := by
    by_contra! h
    exact hu.not_gt (max_lt h (mul_lt_of_lt_one_left (hr.trans_lt h) hp1))
  change ‖(x i : F)‖ ≤ r
  rw [(hx i).norm hp1, norm_pow]
  exact (pow_le_pow_left₀ (norm_nonneg _) (hy i) p).trans hineq

end ScottishTwentyFive.Eventual.Stable.Kummer
end
