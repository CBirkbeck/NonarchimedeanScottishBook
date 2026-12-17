module

public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.LinearAlgebra.Pi

/-! # Contractive left inverses of finite ultrametric isometries -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Stable

open IsUltrametricDist

variable {F : Type} [NormedField F] [IsUltrametricDist F] {I J : Type}
    [DecidableEq I] [Fintype J]

/-- Extend any bounded row of data on an orthonormal family by successive
unit pivots. The field need not be complete. -/
theorem extend_row (s : Finset I) (e : I → J → F) (he : ∀ i, ‖e i‖ ≤ 1)
    (h : ∀ a : I → F, ∀ i ∈ s, ‖a i‖ ≤ ‖∑ j ∈ s, a j • e j‖)
    (y : I → F) (hy : ∀ i, ‖y i‖ ≤ 1) :
    ∃ l : (J → F) →ₗ[F] F, (∀ x, ‖l x‖ ≤ ‖x‖) ∧ ∀ i ∈ s, l (e i) = y i := by
  have sub_le (x y : F) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
    simpa [sub_eq_add_neg] using norm_add_le_max x (-y)
  induction s using Finset.induction_on generalizing e y with
  | empty => exact ⟨0, by simp, by simp⟩
  | @insert k s hk ih =>
    have hk1 : 1 ≤ ‖e k‖ := by
      simpa [ite_smul] using h (fun i ↦ if i = k then 1 else 0) k (Finset.mem_insert_self _ _)
    obtain ⟨j, hj⟩ : ∃ j, 1 ≤ ‖e k j‖ := by
      by_contra! ht
      exact (not_lt.mpr hk1) ((pi_norm_lt_iff zero_lt_one).mpr ht)
    have hkj : ‖e k j‖ = 1 := le_antisymm ((norm_le_pi_norm _ _).trans (he k)) hj
    let u : (J → F) →ₗ[F] F := (e k j)⁻¹ • LinearMap.proj j
    have hu (x : J → F) : ‖u x‖ ≤ ‖x‖ := by
      change ‖(e k j)⁻¹ * x j‖ ≤ _
      rw [norm_mul, norm_inv, hkj, inv_one, one_mul]
      exact norm_le_pi_norm _ _
    have huk : u (e k) = 1 :=
      inv_mul_cancel₀ (norm_pos_iff.mp (hkj ▸ zero_lt_one : 0 < ‖e k j‖))
    let P : (J → F) →ₗ[F] (J → F) := LinearMap.id - u.smulRight (e k)
    have hPx (x : J → F) : P x = x - u x • e k := rfl
    have hP (x : J → F) : ‖P x‖ ≤ ‖x‖ := by
      rw [hPx]
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun t ↦ ?_
      rw [Pi.sub_apply, Pi.smul_apply]
      refine (sub_le _ _).trans (max_le (norm_le_pi_norm _ _) ?_)
      rw [norm_smul]
      exact (mul_le_of_le_one_right (norm_nonneg _) ((norm_le_pi_norm _ _).trans (he k))).trans
        (hu x)
    have h' (a : I → F) (i) (hi : i ∈ s) :
        ‖a i‖ ≤ ‖∑ j ∈ s, a j • P (e j)‖ := by
      let v := ∑ j ∈ s, a j • e j
      let b := Function.update a k (-u v)
      have hb (t) (ht : t ∈ s) : b t = a t :=
        Function.update_of_ne (fun eq : t = k ↦ hk (eq ▸ ht)) _ _
      have H := h b i (Finset.mem_insert_of_mem hi)
      rw [hb i hi, Finset.sum_insert hk,
        Finset.sum_congr (s₁ := s) (s₂ := s) (f := fun j ↦ b j • e j)
          (g := fun j ↦ a j • e j) rfl (fun t ht ↦ by rw [hb t ht])] at H
      have hv : ∑ j ∈ s, a j • P (e j) = P v := by simp [v, map_sum]
      rw [hv, hPx, sub_eq_neg_add, ← neg_smul]
      exact (show b k = -u v by simp [b]) ▸ H
    let z (i : I) := y i - u (e i) * y k
    have hz (i : I) : ‖z i‖ ≤ 1 := by
      refine (sub_le _ _).trans (max_le (hy i) ?_)
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hy k)).trans ((hu _).trans (he i))
    obtain ⟨l, hl, hl'⟩ := ih (fun i ↦ P (e i)) (fun i ↦ (hP _).trans (he i)) h' z hz
    refine ⟨l.comp P + u.smulRight (y k), fun x ↦ ?_, fun i hi ↦ ?_⟩
    · change ‖l (P x) + u x * y k‖ ≤ _
      refine (norm_add_le_max _ _).trans (max_le ((hl _).trans (hP _)) ?_)
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hy k)).trans (hu x)
    · change l (P (e i)) + u (e i) * y k = _
      rcases Finset.mem_insert.mp hi with rfl | hi
      · simp [hPx, huk]
      · rw [hl' i hi]
        exact sub_add_cancel _ _

/-- An isometry between finite sup-norm spaces has an integral left inverse. -/
theorem matrix_left [Fintype I] (e : I → J → F) (he : ∀ i j, ‖e i j‖ ≤ 1)
    (h : ∀ a : I → F, ∀ i, ‖a i‖ ≤ ‖∑ j, a j • e j‖) :
    ∃ M : I → J → F, (∀ i j, ‖M i j‖ ≤ 1) ∧
      ∀ i k, ∑ j, M i j * e k j = if i = k then 1 else 0 := by
  classical
  choose l hl hl' using fun i : I ↦ extend_row Finset.univ e
    (fun k ↦ (pi_norm_le_iff_of_nonneg zero_le_one).mpr (he k)) (fun a k _ ↦ h a k)
    (fun k ↦ if i = k then 1 else 0) (fun k ↦ by split <;> simp)
  refine ⟨fun i j ↦ l i (Pi.single j 1), fun i j ↦ (hl i _).trans ?_, fun i k ↦ ?_⟩
  · simp [Pi.norm_single]
  · have H : ∑ j, e k j • (Pi.single j 1 : J → F) = e k := by
      ext t
      simp [Finset.sum_apply, Pi.single_apply]
    have hL := congrArg (l i) H
    rw [map_sum, hl' i k (Finset.mem_univ _)] at hL
    refine Eq.trans ?_ hL
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]

end ScottishTwentyFive.Eventual.Stable
end
