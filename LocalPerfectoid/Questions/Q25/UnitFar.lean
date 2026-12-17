module

public import LocalPerfectoid.Questions.Q25.TraceFar

/-! # Separation from the ground field in extensions of prime degree -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Stable

open Module Finset IsUltrametricDist Polynomial IntermediateField
open scoped IntermediateField

variable {M : Type} [NontriviallyNormedField M] [IsUltrametricDist M]

private theorem coeff_prod_le_eval {z : M} (hz : ‖z‖ = 1) (c : M)
    (a : Multiset M) (ha : ∀ α ∈ a, 1 ≤ ‖z - α‖) (n : ℕ) :
    ‖(C c * (a.map (X - C ·)).prod).coeff n‖ ≤
      ‖eval z (C c * (a.map (X - C ·)).prod)‖ := by
  induction a using Multiset.induction_on generalizing n with
  | empty =>
    cases n with
    | zero => simp
    | succ n => simp
  | @cons α a ih =>
    have hα := ha α (Multiset.mem_cons_self _ _)
    have hα' : ‖α‖ ≤ ‖z - α‖ := by
      calc
        _ = ‖z + -(z - α)‖ := by rw [← sub_eq_add_neg, sub_sub_cancel]
        _ ≤ _ := (norm_add_le_max _ _).trans (by rw [norm_neg, hz]; exact max_le hα le_rfl)
    have h := ih fun β hβ ↦ ha β (Multiset.mem_cons_of_mem hβ)
    rw [Multiset.map_cons, Multiset.prod_cons, mul_comm (X - C α), ← mul_assoc, eval_mul,
      eval_sub, eval_X, eval_C, norm_mul]
    cases n with
    | zero =>
      rw [coeff_zero_eq_eval_zero, eval_mul, eval_sub, eval_X, eval_C, zero_sub,
        ← coeff_zero_eq_eval_zero, norm_mul, norm_neg]
      exact mul_le_mul (h 0) hα' (norm_nonneg _) (norm_nonneg _)
    | succ n =>
      rw [coeff_mul_X_sub_C, sub_eq_add_neg]
      apply (norm_add_le_max _ _).trans
      rw [norm_neg, norm_mul]
      exact max_le ((h n).trans (le_mul_of_one_le_right (norm_nonneg _) hα))
        (mul_le_mul (h (n + 1)) hα' (norm_nonneg _) (norm_nonneg _))

variable {E L : Type} [NontriviallyNormedField E] [IsUltrametricDist E]
    [NontriviallyNormedField L] [NormedAlgebra E L] [FiniteDimensional E L]
    [IsUltrametricDist L] [CompleteSpace L] {p : ℕ} [Fact p.Prime]

theorem coeff_le_aeval_of_far (hp : ‖(p : E)‖ < 1) (hr : finrank E L = p)
    {z : L} (hz : ‖z‖ = 1) (hf : ∀ x : E, 1 ≤ ‖z - algebraMap E L x‖)
    (P : E[X]) (hP : P.natDegree < p) (n : ℕ) : ‖P.coeff n‖ ≤ ‖aeval z P‖ := by
  by_cases h : P = 0
  · simp [h]
  let M := AlgebraicClosure L
  let _ := spectralNorm.nontriviallyNormedField L M
  let _ := spectralNorm.normedAlgebra L M
  have := ultra_extension L M
  have : Algebra.IsAlgebraic E M := Algebra.IsAlgebraic.trans E L M
  let Q := P.map (algebraMap E M)
  let z' := algebraMap L M z
  have hz' : ‖z'‖ = 1 := (norm_algebraMap' M z).trans hz
  have ha : ∀ α ∈ Q.roots, 1 ≤ ‖z' - α‖ := by
    intro α hα
    apply trace_far hp hr hf
    have hv : aeval α P = 0 := (mem_roots_map h).mp hα
    exact lt_of_le_of_lt (natDegree_le_of_dvd (minpoly.dvd E α hv) h) hP
  have H := coeff_prod_le_eval hz' Q.leadingCoeff Q.roots ha n
  rw [← (IsAlgClosed.splits Q).eq_prod_roots] at H
  have H' : eval z' Q = algebraMap L M (aeval z P) := by
    rw [show Q = P.map (algebraMap E M) from rfl, eval_map_algebraMap]
    exact aeval_algHom_apply (IsScalarTower.toAlgHom E L M) z P
  rw [H', norm_algebraMap', show Q = P.map (algebraMap E M) from rfl, coeff_map,
    IsScalarTower.algebraMap_apply E L M, norm_algebraMap', norm_algebraMap'] at H
  exact H

/-- A separating unit in a degree-`p` extension gives an orthonormal power basis. -/
theorem unitBasis_of_far (hp : ‖(p : E)‖ < 1) (hr : finrank E L = p)
    {z : L} (hz : ‖z‖ = 1) (hf : ∀ x : E, 1 ≤ ‖z - algebraMap E L x‖) :
    UnitBasis E L := by
  unfold UnitBasis
  rw [hr]
  refine ⟨fun i ↦ z ^ i.val, fun i ↦ by rw [norm_pow, hz, one_pow], ?_⟩
  intro a i
  let P := ∑ j : Fin p, C (a j) * X ^ j.val
  have hd : P.natDegree ≤ p - 1 := by
    apply natDegree_sum_le_of_forall_le
    intro j _
    exact (natDegree_C_mul_le _ _).trans
      (by rw [natDegree_X_pow]; exact Nat.le_sub_one_of_lt j.isLt)
  have h := coeff_le_aeval_of_far hp hr hz hf P (hd.trans_lt
    (Nat.sub_lt (Fact.out : p.Prime).pos Nat.one_pos)) i.val
  simpa only [P, finsetSum_coeff, coeff_C_mul_X_pow, Fin.val_inj, sum_ite_eq, mem_univ,
    ite_true, map_sum, map_mul, aeval_C, map_pow, aeval_X, Algebra.smul_def] using h

end ScottishTwentyFive.Eventual.Stable
end
