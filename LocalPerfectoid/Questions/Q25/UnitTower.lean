module

public import LocalPerfectoid.Questions.Q25.TraceUnit

/-! # Tower and subfield properties of orthonormal bases -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Stable

open Function Module Finset IsUltrametricDist Polynomial IntermediateField
open scoped IntermediateField

variable {F E L : Type} [NontriviallyNormedField F] [NontriviallyNormedField E]
    [NontriviallyNormedField L] [NormedAlgebra F E] [NormedAlgebra F L]
    [NormedAlgebra E L] [IsScalarTower F E L]

theorem UnitBasis.trans (h₁ : UnitBasis F E) (h₂ : UnitBasis E L) : UnitBasis F L := by
  obtain ⟨e, he, h⟩ := h₁
  obtain ⟨f, hf, h'⟩ := h₂
  let σ : Fin (finrank F L) ≃ Fin (finrank E L) × Fin (finrank F E) :=
    Fintype.equivOfCardEq (by simp [mul_comm (finrank E L), finrank_mul_finrank])
  refine ⟨fun i ↦ e (σ i).2 • f (σ i).1, fun i ↦ ?_, ?_⟩
  · rw [norm_smul, he, hf, one_mul]
  intro a i
  let b (j : Fin (finrank E L)) (k : Fin (finrank F E)) := a (σ.symm (j, k))
  let c (j : Fin (finrank E L)) := ∑ k, b j k • e k
  have H := (h (b (σ i).1) (σ i).2).trans (h' c (σ i).1)
  have hi : b (σ i).1 (σ i).2 = a i := by simp [b]
  rw [hi] at H
  rw [← Equiv.sum_comp σ.symm, Fintype.sum_prod_type]
  simpa only [c, b, σ.apply_symm_apply, sum_smul, smul_assoc] using H

variable [FiniteDimensional F L] [IsUltrametricDist L]

omit [NormedAlgebra F E] [NormedAlgebra E L] [IsScalarTower F E L] in
private theorem UnitBasis.functional (h : UnitBasis F L) (x : L) :
    ∃ φ : L →ₗ[F] F, (∀ y, ‖φ y‖ ≤ ‖y‖) ∧ ‖φ x‖ = ‖x‖ := by
  obtain ⟨e, he, h⟩ := h
  have hi : LinearIndependent F e := by
    refine Fintype.linearIndependent_iff.mpr (fun a ha i ↦ ?_)
    have h' := h a i
    rw [ha, norm_zero] at h'
    exact norm_eq_zero.mp (le_antisymm h' (norm_nonneg _))
  have : Nonempty (Fin (finrank F L)) := Fin.pos_iff_nonempty.mp finrank_pos
  let b := basisOfLinearIndependentOfCardEqFinrank hi (by simp)
  have hb : ∀ y, ∑ i, b.equivFun y i • e i = y := by
    intro y
    simpa only [b, Basis.equivFun_symm_apply, coe_basisOfLinearIndependentOfCardEqFinrank]
      using b.equivFun.symm_apply_apply y
  obtain ⟨i, -, hi⟩ := exists_max_image univ (fun j ↦ ‖b.equivFun x j‖) univ_nonempty
  have H (y : L) : ‖b.equivFun y i‖ ≤ ‖y‖ := by
    simpa only [hb] using h (b.equivFun y) i
  refine ⟨(LinearMap.proj i).comp b.equivFun.toLinearMap, H, le_antisymm (H x) ?_⟩
  change ‖x‖ ≤ ‖b.equivFun x i‖
  conv_lhs => rw [← hb x]
  apply norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
  intro j hj
  rw [norm_smul, he, mul_one]
  exact hi j hj

omit [IsUltrametricDist L] in
private theorem unitBasis_of_functionals [IsUltrametricDist F]
    (H : ∀ x : L, ∃ φ : L →ₗ[F] F, (∀ y, ‖φ y‖ ≤ ‖y‖) ∧ ‖φ x‖ = ‖x‖) :
    UnitBasis F L := by
  have aux : ∀ n ≤ finrank F L, ∃ e : Fin n → L, ∃ f : Fin n → L →ₗ[F] F,
      (∀ i, ‖e i‖ = 1) ∧ (∀ i y, ‖f i y‖ ≤ ‖y‖) ∧
      ∀ i j, f i (e j) = if i = j then 1 else 0 := by
    intro n
    induction n with
    | zero => exact fun _ ↦ ⟨Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i,
        fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
    | succ n ih =>
      intro hn
      obtain ⟨e, f, he, hf, h⟩ := ih (Nat.le_of_succ_le hn)
      have hd : finrank F (Fin n → F) < finrank F L := by simpa using hn
      obtain ⟨x, hx, hx'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (LinearMap.ker_ne_bot_of_finrank_lt (f := LinearMap.pi f) hd)
      obtain ⟨φ, hφ, hxφ⟩ := H x
      have hφx : φ x ≠ 0 := norm_ne_zero_iff.mp (by rw [hxφ]; exact norm_ne_zero_iff.mpr hx')
      let z := (φ x)⁻¹ • x
      have hz : ‖z‖ = 1 := by
        unfold z
        rw [norm_smul, norm_inv, hxφ, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx')]
      have hz' (i : Fin n) : f i z = 0 := congrFun
        (LinearMap.mem_ker.mp ((LinearMap.ker (LinearMap.pi f)).smul_mem (φ x)⁻¹ hx)) i
      let ψ := φ - ∑ i, φ (e i) • f i
      have hψ (y : L) : ‖ψ y‖ ≤ ‖y‖ := by
        simp only [ψ, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply,
          smul_eq_mul]
        rw [sub_eq_add_neg]
        apply (norm_add_le_max _ _).trans
        rw [norm_neg]
        refine max_le (hφ y) (norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) ?_)
        intro i _
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) ((hφ (e i)).trans_eq (he i))).trans (hf i y)
      have hψz : ψ z = 1 := by
        simp only [ψ, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, hz',
          smul_zero,
          sum_const_zero, sub_zero]
        rw [show z = (φ x)⁻¹ • x from rfl, map_smul, smul_eq_mul, inv_mul_cancel₀ hφx]
      have hψe (i : Fin n) : ψ (e i) = 0 := by
        simp [ψ, LinearMap.sum_apply, h]
      refine ⟨Fin.cons z e, Fin.cons ψ f, ?_, ?_, ?_⟩
      · intro i
        cases i using Fin.cases <;> simp [hz, he]
      · intro i
        cases i using Fin.cases <;> simp [hψ, hf]
      · intro i j
        cases i using Fin.cases <;> cases j using Fin.cases <;> simp
          [hψz, hψe, hz', h, Ne.symm (Fin.succ_ne_zero _)]
  obtain ⟨e, f, he, hf, h⟩ := aux _ le_rfl
  refine ⟨e, he, fun a i ↦ ?_⟩
  simpa [map_sum, h] using hf i (∑ j, a j • e j)

theorem UnitBasis.of_tower [FiniteDimensional F E] [IsUltrametricDist F]
    (h : UnitBasis F L) : UnitBasis F E := by
  apply unitBasis_of_functionals
  intro x
  obtain ⟨φ, hφ, hx⟩ := h.functional (algebraMap E L x)
  refine ⟨φ.comp (IsScalarTower.toAlgHom F E L).toLinearMap, fun y ↦ ?_, ?_⟩
  · exact (hφ (algebraMap E L y)).trans_eq (norm_algebraMap' L y)
  · exact hx.trans (norm_algebraMap' L x)

end ScottishTwentyFive.Eventual.Stable
end
