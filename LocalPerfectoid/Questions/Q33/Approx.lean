module
public import LocalPerfectoid.Questions.Q33.Power
import Mathlib.Tactic.Ring

/-! # Approximate pth roots in the weighted Laurent extension

Divide the Laurent exponent by p and take an approximate root of the
coefficient. The uniform relative error on the coefficient ring absorbs
the unbounded range of the Laurent weights.
-/

@[expose] public section
noncomputable section
namespace ScottishThirtyThree.Laurent
open ScottishThirtyTwo.Laurent IsUltrametricDist UniformSpace

variable {A : Type} [NormedCommRing A] [IsUltrametricDist A] [NormOneClass A]
  (p : ℕ) [hp : Fact p.Prime] (h : ∀ a : A, ‖a ^ p‖ = ‖a‖ ^ p)
  (hpA : ‖(p : A)‖ ≤ Real.exp (-1))
  (hr : ∀ a : A, ∃ b : A, ‖a - b ^ p‖ ≤ Real.exp (-1) * ‖a‖)

theorem small : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)

include h hpA hr in
private theorem root_mono (i : I) (a : A) (ha : ‖mono i a‖ ≤ 1) :
    ∃ y : D A, ‖y‖ ≤ 1 ∧ ‖mono i a - y ^ p‖ ≤ Real.exp (-1) := by
  obtain ⟨b, hb⟩ := hr a
  let j := (p : ℚ)⁻¹ • i
  have hj : p • j = i := by
    rw [← Nat.cast_smul_eq_nsmul ℚ]
    exact smul_inv_smul₀ (by exact_mod_cast hp.out.ne_zero : (p : ℚ) ≠ 0) i
  let y := mono j b
  have he : mono i a - y ^ p = mono i (a - b ^ p) := by
    rw [show y = mono j b from rfl, mono_pow, hj, sub_eq_iff_eq_add, ← mono_add, sub_add_cancel]
  have hd : ‖mono i a - y ^ p‖ ≤ Real.exp (-1) := by
    rw [he, norm_mono]
    refine (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le).trans ?_
    rw [mul_assoc, ← norm_mono]
    exact mul_le_of_le_one_right (Real.exp_pos _).le ha
  refine ⟨y, ?_, hd⟩
  by_contra! hy
  have hl := one_lt_pow₀ hy hp.out.ne_zero
  rw [← prime_pow_D p h (hpA.trans_lt small)] at hl
  exact hl.not_ge (by
    rw [show y ^ p = mono i a - (mono i a - y ^ p) by abel, sub_eq_add_neg]
    refine (norm_add_le_max _ _).trans (max_le ha ?_)
    rw [norm_neg]
    exact hd.trans small.le)

include h hpA hr in
theorem root_D (x : D A) (hx : ‖x‖ ≤ 1) : ∃ y : D A, ‖y ^ p - x‖ ≤ Real.exp (-1) := by
  choose y hy he using fun i ↦ root_mono p h hpA hr i (cf x i) ((term_bound x i).trans hx)
  let s := (cf x).support
  have hd : ‖x - ∑ i ∈ s, y i ^ p‖ ≤ Real.exp (-1) := by
    have hsum : ∑ i ∈ s, mono i (cf x i) = x := expand x
    rw [← hsum, ← Finset.sum_sub_distrib]
    exact norm_sum_le_of_forall_le_of_nonneg (Real.exp_pos _).le fun i _ ↦ he i
  have hm := mixed_sum p s y zero_le_one (fun i _ ↦ hy i)
  rw [one_pow, mul_one, norm_nat_D] at hm
  refine ⟨∑ i ∈ s, y i, ?_⟩
  rw [← sub_add_sub_cancel _ (∑ i ∈ s, y i ^ p) x]
  refine (norm_add_le_max _ _).trans (max_le (hm.trans hpA) ?_)
  rwa [norm_sub_rev]

include h hpA hr in
theorem root_B (x : B A) (hx : ‖x‖ ≤ 1) : ∃ y : B A, ‖y ^ p - x‖ ≤ Real.exp (-1) := by
  obtain ⟨a, ha⟩ := Metric.denseRange_iff.mp Completion.denseRange_coe x _ (Real.exp_pos (-1))
  change dist x (↑a : B A) < _ at ha
  rw [dist_comm, dist_eq_norm] at ha
  have hle : ‖a‖ ≤ 1 := by
    rw [← Completion.norm_coe a, ← sub_add_cancel (↑a : B A) x]
    exact (norm_add_le_max _ _).trans (max_le (ha.trans small).le hx)
  obtain ⟨b, hb⟩ := root_D p h hpA hr a hle
  refine ⟨b, ?_⟩
  rw [← sub_add_sub_cancel _ (↑a : B A) x]
  refine (norm_add_le_max _ _).trans (max_le ?_ ha.le)
  have he : (↑(b ^ p) : B A) = (↑b : B A) ^ p := map_pow Completion.coeRingHom b p
  rwa [← he, ← Completion.coe_sub, Completion.norm_coe]

end ScottishThirtyThree.Laurent
end
