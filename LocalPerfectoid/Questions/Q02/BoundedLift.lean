module

public import LocalPerfectoid.Questions.Q02.CarryEstimate
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Tactic.GCongr

/-!
# From a carry on each monomial to strict surjectivity

The source can be the product of the two charts. Only the source has to
be complete. We iterate on the residual in the target. The ultrametric
inequality avoids any loss in the lifting constant, even if the initial
approximation is nonlinear.
-/

@[expose] public section
open Filter Topology IsUltrametricDist

namespace ScottishBook.Question02.Carry

section Iteration

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [IsUltrametricDist E] [CompleteSpace E]

/-- The inverse bound is unchanged when the error is removed. -/
theorem lift (d : E →+ F) (hd : Continuous d)
    {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hs : δ < 1)
    (approx : ∀ x : F, ∃ y : E, ‖y‖ ≤ M * ‖x‖ ∧ ‖x - d y‖ ≤ δ * ‖x‖)
    (x : F) : ∃ y : E, d y = x ∧ ‖y‖ ≤ M * ‖x‖ := by
  choose f hf he using approx
  let u : ℕ → E := Nat.rec 0 fun _ y ↦ y + f (x - d y)
  have step (n : ℕ) : u (n + 1) = u n + f (x - d (u n)) := rfl
  have err (n : ℕ) : ‖x - d (u n)‖ ≤ δ ^ n * ‖x‖ := by
    induction n with
    | zero => simp [u]
    | succ n ih =>
      rw [step, map_add, ← sub_sub, pow_succ', mul_assoc]
      exact (he _).trans (mul_le_mul_of_nonneg_left ih hδ)
  have bound (n m : ℕ) (hnm : n ≤ m) :
      dist (u n) (u m) ≤ M * (δ ^ n * ‖x‖) := by
    induction m, hnm using Nat.le_induction with
    | base => rw [dist_self]; positivity
    | succ m hm ih =>
      refine (IsUltrametricDist.dist_triangle_max _ (u m) _).trans (max_le ih ?_)
      rw [dist_comm, dist_eq_norm, step, add_sub_cancel_left]
      apply (hf _).trans
      exact mul_le_mul_of_nonneg_left ((err m).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hδ hs.le hm)
          (norm_nonneg _))) hM
  have hzero : Tendsto (fun n : ℕ ↦ δ ^ n * ‖x‖) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hδ hs).mul_const ‖x‖
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_tendsto_0' _ bound (by simpa using hzero.const_mul M))
  refine ⟨y, ?_, le_of_tendsto' hy.norm fun n ↦ ?_⟩
  · have H := le_of_tendsto_of_tendsto'
      (tendsto_const_nhds.sub ((hd.tendsto y).comp hy)).norm hzero err
    exact (sub_eq_zero.mp (norm_le_zero_iff.mp H)).symm
  · simpa [show u 0 = 0 by rfl] using bound 0 n (Nat.zero_le _)

end Iteration

section Basis

variable {K E D ι : Type*} [NontriviallyNormedField K]
  [NormedAddCommGroup E] [IsUltrametricDist E] [CompleteSpace E] [NormedSpace K E]
  [NormedCommRing D] [NormOneClass D] [NormMulClass D] [IsUltrametricDist D]
  [NormedSpace K D]

/-- Finite approximations with no increase of the coefficient bound. -/
def GaussFamily (K : Type*) [NontriviallyNormedField K] [NormedSpace K D]
    (z : ι → D) : Prop :=
  ∀ (x : D) (ε : ℝ), 0 < ε → ∃ (s : Finset ι) (a : ι → K),
    (∀ i ∈ s, ‖a i‖ ≤ ‖x‖) ∧ ‖x - ∑ i ∈ s, a i • z i‖ ≤ ε

/-- A lift for every element of the overlap, starting with the unscaled
error estimate on the monomials. Only the scalar c is inverted in D. -/
theorem lift_of_monomials (d : E →+ D) (hd : Continuous d)
    (hdK : ∀ (a : K) (x : E), d (a • x) = a • d x)
    (c : Dˣ) (hK : ∀ (a : K) (x : D), (c : D) * (a • x) = a • ((c : D) * x))
    {δ : ℝ} (hδ : 0 < δ) (hs : δ < 1)
    {z : ι → D} (hz : GaussFamily K z)
    (h : ∀ i, ∃ y : E, ‖y‖ ≤ 1 ∧ ‖(c : D) * z i - d y‖ ≤ ‖(c : D)‖ * δ)
    (x : D) : ∃ y : E, d y = x ∧ ‖y‖ ≤ ‖(c : D)‖⁻¹ * ‖x‖ := by
  have hc : 0 < ‖(c : D)‖ := by
    have hu := congrArg norm c.mul_inv
    rw [norm_mul, norm_one] at hu
    exact lt_of_le_of_ne (norm_nonneg _)
      (fun h0 ↦ by rw [← h0, zero_mul] at hu; exact zero_ne_one hu)
  apply lift d hd (inv_nonneg.mpr hc.le) hδ.le hs _ x
  intro t
  by_cases ht : t = 0
  · exact ⟨0, by simp [ht], by simp [ht]⟩
  let b := (↑(c⁻¹) : D) * t
  have hb : (c : D) * b = t := c.mul_inv_cancel_left _
  have hb' : ‖b‖ = ‖(c : D)‖⁻¹ * ‖t‖ := by
    rw [← hb, norm_mul (c : D) b, inv_mul_cancel_left₀ hc.ne']
  obtain ⟨s, a, ha, ha'⟩ := hz b (δ * ‖b‖) (by rw [hb']; have := norm_pos_iff.mpr ht; positivity)
  choose y hy hy' using h
  refine ⟨∑ i ∈ s, a i • y i, ?_, ?_⟩
  · rw [← hb']
    refine norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i hi ↦ ?_
    rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hy i)).trans (ha i hi)
  · apply triangle (y := (c : D) * ∑ i ∈ s, a i • z i)
    · rw [← hb, ← mul_sub, norm_mul, norm_mul, mul_left_comm δ]
      exact mul_le_mul_of_nonneg_left ha' hc.le
    · rw [Finset.mul_sum, map_sum, ← Finset.sum_sub_distrib]
      refine norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi ↦ ?_
      rw [hK, hdK, ← smul_sub, norm_smul]
      apply (mul_le_mul (ha i hi) (hy' i) (norm_nonneg _) (norm_nonneg _)).trans
      rw [← hb, norm_mul (c : D) b]
      exact le_of_eq (by ring)

end Basis
end ScottishBook.Question02.Carry
end
