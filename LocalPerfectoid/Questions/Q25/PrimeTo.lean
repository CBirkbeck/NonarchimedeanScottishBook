module

public import LocalPerfectoid.Questions.Q25.TraceUnit

/-! # An orthonormal basis when the degree is a residual unit -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Stable

open Function Module Finset IsUltrametricDist Polynomial IntermediateField
open scoped IntermediateField

variable {F L : Type} [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F]
    [NontriviallyNormedField L] [NormedAlgebra F L] [FiniteDimensional F L]
    [IsUltrametricDist L]

omit [IsUltrametricDist L] [IsUltrametricDist F] [CompleteSpace F] in
private theorem trace_annihilator (hs : ∀ x : L, ∃ a : F, ‖a‖ = ‖x‖)
    {n : ℕ} (hn : n < finrank F L) (e : Fin n → L) :
    ∃ y : L, ‖y‖ = 1 ∧ ∀ i, Algebra.trace F L (y * e i) = 0 := by
  let T : L →ₗ[F] (Fin n → F) :=
    LinearMap.pi (fun i ↦ (Algebra.trace F L).comp (LinearMap.mulRight F (e i)))
  have h : finrank F (Fin n → F) < finrank F L := by simpa using hn
  obtain ⟨x, hx, hx'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := T) h)
  obtain ⟨a, ha⟩ := hs x
  refine ⟨a⁻¹ • x, ?_, ?_⟩
  · rw [norm_smul, norm_inv, ha, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx')]
  · intro i
    exact congrFun (LinearMap.mem_ker.mp ((LinearMap.ker T).smul_mem a⁻¹ hx)) i

/-- Appending reciprocals of trace annihilators is norm preserving whenever
the extension degree is a unit in the valuation ring. -/
theorem unitBasis_of_degree_unit (h : ‖(finrank F L : F)‖ = 1)
    (hs : ∀ x : L, ∃ a : F, ‖a‖ = ‖x‖) : UnitBasis F L := by
  suffices H : ∀ n ≤ finrank F L, ∃ e : Fin n → L, (∀ i, ‖e i‖ = 1) ∧
      ∀ a : Fin n → F, ∀ i, ‖a i‖ ≤ ‖∑ j, a j • e j‖ from H _ le_rfl
  intro n
  induction n with
  | zero =>
    intro _
    exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun _ i ↦ Fin.elim0 i⟩
  | succ n ih =>
    intro hn
    obtain ⟨e, he, hb⟩ := ih (Nat.le_of_succ_le hn)
    obtain ⟨y, hy, ht⟩ := trace_annihilator hs hn e
    have hy' : y ≠ 0 := norm_ne_zero_iff.mp (by rw [hy]; exact one_ne_zero)
    refine ⟨Fin.cons y⁻¹ e, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simp [hy]
      | succ i => simp [he]
    intro a i
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    let x := ∑ j : Fin n, a j.succ • e j
    let z := a 0 • y⁻¹ + x
    have H : Algebra.trace F L (y * z) = (finrank F L : F) * a 0 := by
      unfold z x
      rw [mul_add, mul_smul_comm, mul_inv_cancel₀ hy', Algebra.smul_def, mul_one,
        map_add, Algebra.trace_algebraMap, nsmul_eq_mul, Finset.mul_sum, map_sum]
      simp only [mul_smul_comm, map_smul, ht, smul_zero, sum_const_zero, add_zero]
    have ha := norm_trace_le F (y * z)
    rw [H, norm_mul, h, one_mul, norm_mul, hy, one_mul] at ha
    change ‖a i‖ ≤ ‖z‖
    cases i using Fin.cases with
    | zero => exact ha
    | succ i =>
      refine (hb (fun j ↦ a j.succ) i).trans ?_
      change ‖x‖ ≤ ‖z‖
      have hz : x = z + -(a 0 • y⁻¹) := by unfold z; rw [add_comm, neg_add_cancel_left]
      rw [hz]
      apply (norm_add_le_max _ _).trans
      rw [norm_neg, norm_smul, norm_inv, hy, inv_one, mul_one]
      exact max_le le_rfl ha

end ScottishTwentyFive.Eventual.Stable
end
