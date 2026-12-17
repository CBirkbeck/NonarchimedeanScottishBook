module
public import LocalPerfectoid.Questions.Q20.DeepStage
public import LocalPerfectoid.Questions.Q20.DeepArrays
public import LocalPerfectoid.Questions.Q20.Weighted
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! # Sharp principal divisibility from compatible trace projections -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Fourier.Deep
open Finset Filter TauCeti.Perfectoid
open scoped Classical

universe u v
variable {S : Type u} {R : Type v} [CommRing S] [CommRing R] [Algebra S R]
    {p : ℕ} [hp : Fact p.Prime] (D : Kummer.Data p S)

variable [IsIntegralPerfectoid p S]

theorem unit_shift (e : ℕ) (f : S) : IsUnit (1 + D.t e * f) := by
  have : IsAdicComplete (Ideal.span {D.t e} ^ (p ^ e)) S := by
    rw [Ideal.span_singleton_pow]
    exact IsAdicComplete.span_singleton_of_dvd (D.dvd_t e)
  have : IsAdicComplete (Ideal.span {D.t e}) S :=
    IsAdicComplete.of_pow (pow_ne_zero e hp.out.ne_zero)
  apply Ideal.isUnit_of_sub_one_mem_jacobson
  rw [add_sub_cancel_left]
  exact IsAdicComplete.le_jacobson (Ideal.span {D.t e})
    (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))

variable (Z : Roots p (PadicAlgCl p))
variable [IsLocalization.Away (p : S) R]
local notation "μ" => algebraMap S R

theorem of_trace_formula {ξ : PadicAlgCl p} {k : ℕ} (hξ : ξ ∈ Fourier.D (PadicAlgCl p) p k)
    (hZ : Z.root k = ξ) (x z f : S) (r e : ℕ) (he : x ^ (p ^ k) + p * z = D.t e * f)
    (T : PadicAlgCl p → PadicAlgCl p → R)
    (hT : TraceFormulaAt r D Z (1 + (x ^ (p ^ k) + p * z)) T) :
    ∃ h : S, f ∣ h ^ (degree p k) ∧ (p : S) ∣ (h - D.t r ^ 2 * (D.t r * x)) ^ (p ^ k) := by
  obtain ⟨N, a, h⟩ := approximation hξ
  have hk := D_pos hξ
  let A (j : ℕ) (y : PadicAlgCl p) := if y ∈ H (PadicAlgCl p) p (N j)
    then μ (D.t r) * T y (a j y) else 0
  have hs (j : ℕ) (y : PadicAlgCl p) (hy : y ∉ H (PadicAlgCl p) p (N j)) :
      A j y = 0 := ite_eq_right hy
  have hpR : IsUnit (p : R) := by
    rw [← map_natCast μ]; exact IsLocalization.Away.algebraMap_isUnit _
  let v := ((unit_shift D e f).unit⁻¹).val
  have hv : (1 + μ (D.t e) * μ f) * μ v = 1 := by
    rw [← map_mul, ← map_one μ, ← map_add, ← map_mul, IsUnit.mul_val_inv]
  have hv' : (1 + μ (x ^ (p ^ k) + p * z)) * μ v = 1 := by rw [he, map_mul]; exact hv
  have level (j : ℕ) :
      (∀ y, IsIntegral S (A j y)) ∧
      (∃ c : R, IsIntegral S c ∧
        (∑ y ∈ H (PadicAlgCl p) p (N j), A j y) - μ (D.t r) * μ x = μ (D.t k) * c) ∧
      (∀ n m l, m ≤ j → l ≤ j → N n ≤ m → N n ≤ l →
        ∀ y, IntegralBound S p n (A m y - A l y)) ∧
      (∀ n : ℕ, (n : ℝ) ≤ (degree p k * speed p k - 1) * N j - k * degree p k →
        IntegralBound S p n (tuples (H (PadicAlgCl p) p (N j))
          (ι := Fin (degree p k)) (Z.weight (μ v)) (A j))) := by
    have hj : 1 ≤ N j := ((show 1 ≤ k from hk).trans h.start).trans
      (h.mono.monotone (Nat.zero_le _))
    obtain ⟨B, _, _, _, _, hρ, U, ψ, φ, δ, _, σ, t, w, hU, hφ, hw, hw', hw''⟩ := hT (N j) hj
    let E : Subfield (PadicAlgCl p) := ⊤
    let i := (Subfield.topEquiv.symm.toRingHom.comp (algebraMap ℚ_[p] (PadicAlgCl p))).comp
      PadicInt.Coe.ringHom
    let C (m : ℕ) (l : δ) (y : PadicAlgCl p) : E :=
      ⟨twist (a m) (σ l).toAlgHom.toRingHom (t l) y, trivial⟩
    let w' (l : δ) := algebraMap S B (D.t r) * w l
    rw [map_add, map_one] at hU
    apply stage D h Z hZ r x z (μ v) hξ hpR hv' A hs j hρ U hU E i (fun r ↦ rfl) ψ
      (φ.comp E.subtype) hφ (by trivial) σ t C (fun _ _ _ _ ↦ rfl) w'
    · exact hw'
    · unfold w'
      rw [← mul_sum, hw, mul_one]
    · intro m hm y hy
      by_cases hym : y ∈ H (PadicAlgCl p) p (N m)
      · have hy' := h.cyclotomic m y (Subfield.closure (H (PadicAlgCl p) p (N j) : Set _))
          (fun z hz ↦ Subfield.subset_closure (H_mono (h.mono.monotone hm) hz))
        unfold A
        rw [ite_eq_left hym, map_mul, ← IsScalarTower.algebraMap_apply, hw'' _ hy _ hy', mul_sum]
        exact sum_congr rfl fun l _ ↦ (mul_assoc _ _ _).symm
      · rw [hs _ _ hym, map_zero]
        symm
        apply sum_eq_zero
        intro l _
        change _ * (φ (y ^ (t l) * σ l (a m y)) * _) = 0
        rw [h.support m y hym, map_zero, mul_zero, map_zero, zero_mul, mul_zero]
  refine power_of_arrays D Z (d := degree p k) (k := k) r (Nat.zero_lt_of_lt degree_gt)
    (D.t r * x) f A h.mono.monotone isIntegral_algebraMap isIntegral_algebraMap hv hs
    (fun j ↦ (level j).1) (fun j ↦ by rw [map_mul]; exact (level j).2.1) ?_ ?_
  · exact fun n ↦ ⟨N n, fun j hj l hl ↦ (level (max j l)).2.2.1 n j l
      (le_max_left _ _) (le_max_right _ _) hj hl⟩
  · intro n
    obtain ⟨m, hm⟩ := exists_nat_gt (((n : ℝ) + k * degree p k) / (degree p k * speed p k - 1))
    rw [div_lt_iff₀ (degree_speed hk), mul_comm (m : ℝ)] at hm
    filter_upwards [eventually_ge_atTop m] with j hj
    exact (level j).2.2.2 n (le_sub_iff_add_le.mpr (hm.le.trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hj.trans (h.mono.id_le _)))
        (degree_speed hk).le)))

end ScottishTwenty.Fourier.Deep
end
