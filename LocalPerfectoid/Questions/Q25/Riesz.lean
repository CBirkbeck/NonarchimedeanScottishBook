module

public import LocalPerfectoid.Questions.Q25.Paths
public import Mathlib.Analysis.Normed.Module.RieszLemma
import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Almost orthogonal vectors in a finite extension

A quantitative Riesz induction supplies a basis in the unit ball whose
coordinate lower bound is as close to one as desired. -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual
open Function TauCeti TauCeti.Huber TauCeti.Perfectoid IsUltrametricDist

variable {K E : Type} [NontriviallyNormedField K] [CompleteSpace K]
    [NormedAddCommGroup E] [NormedSpace K E] [IsUltrametricDist E] [FiniteDimensional K E]

/-- One vector separated from a proper subspace by a prescribed distance. -/
theorem separated (F : Submodule K E) (hF : F ≠ ⊤)
    (c d : K) (hc : 1 < ‖c‖) (hcd : ‖c‖ < ‖d‖⁻¹) (hd : 0 < ‖d‖) :
    ∃ b : E, ‖b‖ ≤ 1 ∧ ∀ a : K, ∀ z ∈ F, ‖d‖ * ‖a‖ ≤ ‖a • b + z‖ := by
  obtain ⟨x, hx, hx'⟩ := riesz_lemma_of_norm_lt hc hcd
    F.isClosed_of_finiteDimensional (by
      classical
      by_contra! h
      exact hF (top_unique fun y _ ↦ h y))
  refine ⟨d • x, ?_, ?_⟩
  · rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left hx hd.le).trans_eq (mul_inv_cancel₀ hd.ne')
  intro a z hz
  by_cases ha : a = 0
  · simp [ha]
  have h := hx' (-((a * d)⁻¹ • z)) (F.neg_mem (F.smul_mem _ hz))
  have hn : a * d ≠ 0 := mul_ne_zero ha (norm_pos_iff.mp hd)
  rw [smul_smul, mul_comm ‖d‖, ← norm_mul]
  calc
    ‖a * d‖ ≤ ‖a * d‖ * ‖x - -((a * d)⁻¹ • z)‖ :=
      le_mul_of_one_le_right (norm_nonneg _) h
    _ = _ := by rw [← norm_smul, sub_neg_eq_add, smul_add, smul_inv_smul₀ hn]

/-- Uniform coordinate lower bound for vectors obtained by adjoining
a separated vector at each step. -/
theorem almost_orthogonal (c d : K) (hc : 1 < ‖c‖) (hcd : ‖c‖ < ‖d‖⁻¹)
    (hd : 0 < ‖d‖) (hd' : ‖d‖ < 1) (n : ℕ) (hn : n ≤ Module.finrank K E) :
    ∃ b : Fin n → E, (∀ i, ‖b i‖ ≤ 1) ∧
      ∀ a : Fin n → K, ∀ i, ‖d‖ ^ n * ‖a i‖ ≤ ‖∑ j, a j • b j‖ := by
  induction n with
  | zero => exact ⟨0, fun i ↦ Fin.elim0 i, fun _ i ↦ Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨b, hb, hl⟩ := ih (Nat.le_of_succ_le hn)
    let F := Submodule.span K (Set.range b)
    have hF : F ≠ ⊤ := by
      have hdim : Module.finrank K F ≤ n := by
        exact (finrank_range_le_card (R := K) b).trans_eq (Fintype.card_fin n)
      intro he
      rw [he, finrank_top] at hdim
      omega
    obtain ⟨x, hx, hx'⟩ := separated F hF c d hc hcd hd
    refine ⟨Fin.cons x b, Fin.cases hx (fun i ↦ hb i), ?_⟩
    intro a i
    let z := ∑ j : Fin n, a j.succ • b j
    have hz : z ∈ F := Submodule.sum_mem _ fun j _ ↦
      F.smul_mem _ (Submodule.subset_span (Set.mem_range_self j))
    have he := hx' (a 0) z hz
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    change _ ≤ ‖a 0 • x + z‖
    cases i using Fin.cases with
    | zero =>
      exact (mul_le_mul_of_nonneg_right
        (pow_le_of_le_one hd.le hd'.le (Nat.succ_ne_zero _)) (norm_nonneg _)).trans he
    | succ i =>
      have hu : ‖d‖ * ‖z‖ ≤ ‖a 0 • x + z‖ := by
        have hz' := norm_add_le_max (a 0 • x + z) (-(a 0 • x))
        rw [← sub_eq_add_neg, add_sub_cancel_left, norm_neg] at hz'
        apply (mul_le_mul_of_nonneg_left hz' hd.le).trans
        rw [mul_max_of_nonneg _ _ hd.le, norm_smul]
        apply max_le (mul_le_of_le_one_left (norm_nonneg _) hd'.le)
        exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (norm_nonneg _) hx) hd.le).trans he
      rw [pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left (hl (fun j ↦ a j.succ) i) hd.le).trans hu

end ScottishTwentyFive.Eventual
end
