module
public import LocalPerfectoid.Questions.Q20.DeformBound
import Mathlib.Tactic.Ring

/-! # Scaling a monic polynomial to a small perturbation of its leading monomial -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Image

open TauCeti TauCeti.Huber TauCeti.Perfectoid Filter Topology AddMonoidAlgebra UniformSpace
open LocalPerfectoid.PerfectPoly
open scoped Pointwise

namespace Deform

variable {A R : Type} [CommRing A] [CommRing R] (j : A →+* R) (Y : R) (H : Polynomial A)

def scaled (z : R) : R :=
  ∑ k ∈ Finset.range (H.natDegree + 1), j (H.coeff k) * z ^ (H.natDegree - k) * Y ^ k

lemma scaled_zero (hH : H.Monic) : scaled j Y H 0 = Y ^ H.natDegree := by
  unfold scaled
  rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun i hi ↦ by
    rw [zero_pow (Nat.sub_pos_of_lt (Finset.mem_range.mp hi)).ne', mul_zero, zero_mul])]
  simp [hH.coeff_natDegree]

lemma scaled_unit {z : R} (hz : IsUnit z) :
    scaled j Y H z = z ^ H.natDegree * Polynomial.eval₂ j ((↑hz.unit⁻¹ : R) * Y) H := by
  unfold scaled
  rw [Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hle : i ≤ H.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hpow : z ^ H.natDegree * (↑hz.unit⁻¹ : R) ^ i = z ^ (H.natDegree - i) := by
    conv_lhs => rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc, ← mul_pow, hz.mul_val_inv,
      one_pow, mul_one]
  rw [mul_pow, ← hpow]
  ring

variable [UniformSpace R] [IsUniformAddGroup R] [IsTopologicalRing R]

theorem scaled_regular (hH : H.Monic) (P : PairOfDefinition R) {w : R}
    (hw : IsPseudoUniformizer w) (hw' : w ∈ P.ringOfDefinition)
    (hY : ∀ x, Y ^ H.natDegree * x ∈ P.ringOfDefinition → x ∈ P.ringOfDefinition) :
    ∃ u : R, IsRegular (↑(Polynomial.eval₂ j (u * Y) H) : Completion R) := by
  let b (z : R) := (↑hw.isUnit.unit⁻¹ : R) * (scaled j Y H z - Y ^ H.natDegree)
  have hs : Continuous (scaled j Y H) := by
    unfold scaled
    apply continuous_finsetSum
    intro i _
    exact (continuous_const.mul (continuous_id.pow _)).mul continuous_const
  have hb : Continuous b := continuous_const.mul (hs.sub continuous_const)
  have h₀ : b 0 = 0 := by unfold b; rw [scaled_zero j Y H hH, sub_self, mul_zero]
  have ht : Tendsto (fun m : ℕ ↦ b (w ^ m)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,
      h₀] using hb.continuousAt.tendsto.comp hw.isTopologicallyNilpotent
  obtain ⟨n, hn⟩ := (ht.eventually
    (P.isOpen_ringOfDefinition.mem_nhds P.ringOfDefinition.zero_mem)).exists
  let hu := hw.isUnit.pow n
  refine ⟨↑hu.unit⁻¹, ?_⟩
  have he : (w ^ n) ^ H.natDegree * Polynomial.eval₂ j ((↑hu.unit⁻¹ : R) * Y) H =
      Y ^ H.natDegree + w * b (w ^ n) := by
    rw [← scaled_unit j Y H hu]
    unfold b
    rw [← mul_assoc, hw.isUnit.mul_val_inv, one_mul, add_sub_cancel]
  have hreg := regular P hw hw' hY (b := b (w ^ n)) hn
  rw [← he, Completion.coe_mul] at hreg
  have h := hreg.left.of_mul
  exact ⟨h, fun x y he ↦ h (by dsimp only; rw [mul_comm _ x, mul_comm _ y]; exact he)⟩

end Deform
end ScottishTwenty.Image
end
