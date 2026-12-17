module

public import LocalPerfectoid.Questions.Q25.GaussFactors

/-! # Density of the original field in its finite-dimensional base change -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Stable

open TensorProduct

variable {F K L V : Type} [NormedField F] [NormedField K] [NormedAlgebra F K]
    [Field L] [Algebra F L] [NormedCommRing V] [NormedAlgebra K V]
    (e : K ⊗[F] L ≃ₐ[K] V)

theorem scalar_tmul (a : F) (y : L) :
    e (1 ⊗ₜ[F] (a • y)) = algebraMap F K a • e (1 ⊗ₜ[F] y) := by
  rw [← map_smul, smul_tmul', ← smul_tmul, Algebra.smul_def a, smul_eq_mul]

/-- Approximate a tuple of vectors simultaneously. No choice of norm on
the tensor product itself is needed. -/
theorem dense_tmul (hd : DenseRange (algebraMap F K)) (v : V) (ε : ℝ) (hε : 0 < ε) :
    ∃ y : L, ‖v - e (1 ⊗ₜ[F] y)‖ < ε := by
  obtain ⟨t, rfl⟩ := e.surjective v
  induction t using TensorProduct.inductionOn generalizing ε with
  | tmul c z =>
    let w := e ((1 : K) ⊗ₜ[F] z)
    obtain ⟨a, ha⟩ := hd.exists_dist_lt c (div_pos hε (show 0 < ‖w‖ + 1 by positivity))
    rw [dist_eq_norm_sub] at ha
    refine ⟨a • z, ?_⟩
    have he : e (c ⊗ₜ[F] z) = c • w := by
      unfold w
      rw [← map_smul, smul_tmul', smul_eq_mul, mul_one]
    rw [he, scalar_tmul]
    change ‖c • w - algebraMap F K a • w‖ < ε
    rw [← sub_smul, norm_smul]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      (norm_nonneg _)).trans_lt ((lt_div_iff₀ (by positivity : 0 < ‖w‖ + 1)).mp ha)
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx _ (half_pos hε)
    obtain ⟨b, hb⟩ := hy _ (half_pos hε)
    refine ⟨a + b, ?_⟩
    rw [tmul_add, map_add, map_add, add_sub_add_comm]
    exact (norm_add_le _ _).trans_lt ((add_lt_add ha hb).trans_eq (add_halves ε))

end ScottishTwentyFive.Eventual.Stable
end
