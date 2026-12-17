module

public import LocalPerfectoid.Questions.Q25.GaussFactors

/-! # Orthonormal bases of products of complete extension fields -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Stable

open Module IsUltrametricDist

variable {K I : Type} [NormedField K] [Fintype I] {E : I → Type}
    [∀ i, NormedField (E i)] [∀ i, NormedAlgebra K (E i)] [∀ i, Module.Finite K (E i)]

theorem pi_ultra [∀ i, IsUltrametricDist (E i)] : IsUltrametricDist (∀ i, E i) := by
  constructor
  intro x y z
  simp only [dist_eq_norm_sub]
  refine (pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg _))).mpr fun i ↦ ?_
  have h := IsUltrametricDist.dist_triangle_max (x i) (y i) (z i)
  simp only [dist_eq_norm_sub] at h
  exact h.trans (max_le_max (norm_le_pi_norm (x - y) i) (norm_le_pi_norm (y - z) i))

/-- Assemble the bases using disjoint supports. -/
theorem pi_basis [IsUltrametricDist K] [CompleteSpace K] (h : Orthonormal K)
    (n : ℕ) (hn : finrank K (∀ i, E i) = n) :
    ∃ z : Fin n → (∀ i, E i), (∀ i, ‖z i‖ = 1) ∧
      ∀ a : Fin n → K, ∀ i, ‖a i‖ ≤ ‖∑ j, a j • z j‖ := by
  classical
  choose b hb hu using fun i ↦ h (E i)
  let J := Σ i, Fin (finrank K (E i))
  let v (j : J) : ∀ i, E i := Pi.single j.1 (b j.1 j.2)
  have hv (j : J) : ‖v j‖ = 1 := by
    unfold v
    rw [Pi.norm_single, TauCeti.norm_eq_spectralNorm K
      (Algebra.IsAlgebraic.isAlgebraic _), hb]
  have hl (a : J → K) (j : J) : ‖a j‖ ≤ ‖∑ k, a k • v k‖ := by
    apply le_trans _ (norm_le_pi_norm _ j.1)
    rw [Fintype.sum_sigma, Finset.sum_apply, Fintype.sum_eq_single j.1]
    · have H := hu j.1 (fun t ↦ a ⟨j.1, t⟩) j.2
      rw [← TauCeti.norm_eq_spectralNorm K (Algebra.IsAlgebraic.isAlgebraic _)] at H
      simpa only [Finset.sum_apply, Pi.smul_apply, v, Pi.single_eq_same, ← Algebra.smul_def] using H
    · intro i hi
      simp [Finset.sum_apply, v, Pi.single_eq_of_ne (Ne.symm hi)]
  have hcard : Fintype.card J = n := by
    rw [← hn, finrank_pi_fintype]
    simp [J, Fintype.card_sigma]
  let s := Fintype.equivFinOfCardEq hcard
  refine ⟨fun j ↦ v (s.symm j), fun j ↦ hv _, fun a i ↦ ?_⟩
  have H := hl (fun t ↦ a (s t)) (s.symm i)
  rw [s.apply_symm_apply] at H
  rw [← s.sum_comp (fun j ↦ a j • v (s.symm j))]
  simpa only [s.symm_apply_apply] using H

/-- A perturbation by less than half a unit preserves orthonormality. -/
theorem perturb {V : Type} [NormedAddCommGroup V] [NormedSpace K V] [IsUltrametricDist V]
    {x y : I → V} (hx : ∀ i, ‖x i‖ = 1)
    (h : ∀ a : I → K, ∀ i, ‖a i‖ ≤ ‖∑ j, a j • x j‖)
    (hy : ∀ i, ‖x i - y i‖ < 1 / 2) :
    (∀ i, ‖y i‖ = 1) ∧ ∀ a : I → K, ∀ i, ‖a i‖ ≤ ‖∑ j, a j • y j‖ := by
  constructor
  · intro i
    have H : ‖x i + -y i‖ < max ‖x i‖ ‖ - y i‖ := by
      rw [← sub_eq_add_neg]
      exact (hy i).trans_le (le_max_of_le_left (by rw [hx]; norm_num))
    simpa [hx, eq_comm] using norm_eq_of_add_norm_lt_max H
  · intro a i
    let X : V := ∑ j, a j • x j
    let Y : V := ∑ j, a j • y j
    by_cases hX : ‖X‖ = 0
    · exact (h a i).trans (hX.le.trans (norm_nonneg _))
    have hX' := lt_of_le_of_ne (norm_nonneg X) (Ne.symm hX)
    have hxy : ‖X + -Y‖ ≤ ‖X‖ / 2 := by
      rw [← sub_eq_add_neg, show X - Y = ∑ j, a j • (x j - y j) by
        simp only [X, Y, smul_sub, Finset.sum_sub_distrib]]
      apply norm_sum_le_of_forall_le_of_nonneg (by positivity)
      intro j _
      rw [norm_smul, div_eq_mul_one_div]
      exact mul_le_mul (h a j) (hy j).le (norm_nonneg _) (norm_nonneg _)
    have H := norm_eq_of_add_norm_lt_max (hxy.trans_lt
      ((half_lt_self hX').trans_le (le_max_left _ _)))
    rw [norm_neg] at H
    exact (h a i).trans H.le

end ScottishTwentyFive.Eventual.Stable
end
