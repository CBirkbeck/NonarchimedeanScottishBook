module

public import LocalPerfectoid.Questions.Q25.KummerSplit

/-! # Realizing pure-coordinate functionals via multiplication -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Stable.Kummer

open Finset IsUltrametricDist

variable {σ C F I : Type} [NontriviallyNormedField C] [NontriviallyNormedField F]
    {φ : MvPolynomial σ C →+* F} [Fintype σ] [DecidableEq σ] [Fintype I] [DecidableEq I]
    [IsUltrametricDist F] (p : ℕ) [Fact p.Prime]

local notation "H" => pureField p φ
local notation "J" => σ → Fin p

/-- A contractive left inverse on the full monomial coordinates gives
a matrix of multipliers recovering the input modulo the mixed terms. -/
theorem dual (G : Gauss φ) (A B : I → I × J → H)
    (hb : ∀ i j, ‖B i j‖ ≤ 1)
    (he : ∀ i k, ∑ j, B i j * A k j = if i = k then 1 else 0) :
    ∃ M : I → I → F, (∀ i j, ‖M i j‖ ≤ 1) ∧ ∀ i (x : I → H),
      (∑ j, M i j * (∑ l, ((∑ k, x k * A k (j, l) : H) : F) * mon p φ l)) -
        (x i : F) ∈ mixed p φ := by
  let M (i j : I) := ∑ l, (B i (j, l) : F) * (mon p φ l)⁻¹
  refine ⟨M, fun i j ↦ ?_, fun i x ↦ ?_⟩
  · apply norm_sum_le_of_forall_le_of_nonneg zero_le_one
    intro l _
    rw [norm_mul, norm_inv, G.mon_norm, inv_one, mul_one]
    exact hb _ _
  let a (j : I) (l : J) := ∑ k, x k * A k (j, l)
  have h : ∑ j, ∑ l, B i (j, l) * a j l = x i := by
    change ∑ j, ∑ l, B i (j, l) * (∑ k, x k * A k (j, l)) = x i
    rw [← Fintype.sum_prod_type' (f := fun j l ↦ B i (j, l) * ∑ k, x k * A k (j, l))]
    simp_rw [mul_sum, mul_left_comm (B i _) (x _)]
    rw [sum_comm]
    simp_rw [← mul_sum, he]
    simp
  have h' := congrArg (fun v : H ↦ (v : F)) h
  simp only [AddSubmonoidClass.coe_finsetSum] at h'
  rw [← h', ← sum_sub_distrib]
  apply (mixed p φ).sum_mem
  intro j _
  unfold M
  rw [sum_mul, ← sum_sub_distrib]
  apply (mixed p φ).sum_mem
  intro l _
  rw [mul_assoc, show ((B i (j, l) * a j l : H) : F) = (B i (j, l) : F) * (a j l : F) from rfl,
    ← mul_sub]
  exact mixed_mul (B i (j, l)).property (extract p G (a j) l)

end ScottishTwentyFive.Eventual.Stable.Kummer
end
