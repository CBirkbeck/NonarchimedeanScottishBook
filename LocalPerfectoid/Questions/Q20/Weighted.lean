module
public import LocalPerfectoid.Questions.Q20.Stage
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! # From compatible weighted trace formulas to a uniform integral equation -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Fourier
open Finset Filter TauCeti.Perfectoid
open scoped Classical

universe u v
variable {S : Type u} {R : Type v} [CommRing S] [CommRing R] [Algebra S R]
    {p : ℕ} [hp : Fact p.Prime] (D : Kummer.Data p S)

/-- The same two integral scale factors apply at every stage. -/
theorem scales : ∃ b c : S, b * D.t 3 * D.t 2 = (p : S) ∧
    b * D.t 1 = (p : S) * D.t 4 ^ 2 * c := by
  have hh : p ^ 2 + p + 2 ≤ p ^ 3 := by
    have hu := hp.out.two_le
    nlinarith [Nat.mul_le_mul_right (p ^ 2) hu]
  have hj : p ^ 2 + p ≤ p ^ 4 :=
    (show p ^ 2 + p ≤ p ^ 3 by omega).trans (Nat.pow_le_pow_right hp.out.pos (by decide))
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hj
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hh
  have h3 : D.t 3 = D.t 4 ^ p := (D.roots 3).symm
  have h2 : D.t 2 = D.t 4 ^ (p ^ 2) := by rw [← D.roots 2, h3, ← pow_mul, sq]
  have h1 : D.t 1 = D.t 4 ^ (p ^ 3) := by rw [← D.roots 1, h2, ← pow_mul, ← pow_succ]
  have h0 : (p : S) = D.e.val * D.t 4 ^ (p ^ 4) := by rw [D.root_compat, D.base]
  refine ⟨D.e.val * D.t 4 ^ m, D.t 4 ^ n, ?_, ?_⟩
  · rw [h3, h2, h0, hm, pow_add, pow_add]
    ring
  · rw [h1, h0, hm, hn, pow_add, pow_add, pow_add, pow_add, pow_add]
    ring

variable [IsIntegralPerfectoid p S]

theorem unit_parameter (f : S) : IsUnit (1 + D.t 1 * f) := by
  have ht : (p : S) ∣ D.t 1 ^ p := by simpa only [pow_one] using D.dvd_t 1
  have : IsAdicComplete (Ideal.span {D.t 1} ^ p) S := by
    rw [Ideal.span_singleton_pow]
    exact IsAdicComplete.span_singleton_of_dvd ht
  have : IsAdicComplete (Ideal.span {D.t 1}) S := IsAdicComplete.of_pow hp.out.ne_zero
  apply Ideal.isUnit_of_sub_one_mem_jacobson
  rw [add_sub_cancel_left]
  exact IsAdicComplete.le_jacobson (Ideal.span {D.t 1})
    (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))

variable (Z : Roots p (PadicAlgCl p))

/-- A purely algebraic condition on coefficientwise scalar retractions.
The splitting field can be enlarged after the projection has been
computed, so the cyclotomic embeddings may be taken on the entire
algebraic closure. Only values of the matrix coefficients on finite
cyclotomic subfields are prescribed. -/
def TraceFormulaAt (cut : ℕ) (D : Kummer.Data p S) (Z : Roots p (PadicAlgCl p)) (u : S)
    (T : PadicAlgCl p → PadicAlgCl p → R) : Prop :=
  ∀ s : ℕ, 1 ≤ s → ∃ (B : Type (max u v)) (_ : CommRing B) (_ : Algebra R B) (_ : Algebra S B)
    (_ : IsScalarTower S R B), Function.Injective (algebraMap R B) ∧
    ∃ (U : B) (ψ : ℤ_[p] →+* S) (φ : PadicAlgCl p →+* B)
      (δ : Type) (_ : Fintype δ) (σ : δ → PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)
      (t : δ → ℕ) (w : δ → B),
      U ^ (p ^ s) = algebraMap S B u ∧
      (∀ r, φ (algebraMap ℚ_[p] (PadicAlgCl p) (PadicInt.Coe.ringHom r)) =
        algebraMap S B (ψ r)) ∧
      (∑ l, w l) = 1 ∧
      (∀ l, IsIntegral S (algebraMap S B (D.t cut) * w l)) ∧
      (∀ y ∈ H (PadicAlgCl p) p s, ∀ z ∈ Subfield.closure (H (PadicAlgCl p) p s : Set _),
        algebraMap R B (T y z) = ∑ l, w l * (φ (y ^ (t l) * σ l z) * U ^ (Z.code s y)))

abbrev TraceFormula (D : Kummer.Data p S) (Z : Roots p (PadicAlgCl p)) (u : S)
    (T : PadicAlgCl p → PadicAlgCl p → R) := TraceFormulaAt 3 D Z u T

variable [IsLocalization.Away (p : S) R]
local notation "μ" => algebraMap S R

theorem of_trace_formula {ξ : PadicAlgCl p} (hξ : ξ ∈ Fourier.D (PadicAlgCl p) p 1)
    (hZ : Z.root 1 = ξ) (x z : S)
    (T : PadicAlgCl p → PadicAlgCl p → R)
    (hT : TraceFormula D Z (1 + D.t 1 * (x ^ p + p * z)) T) :
    ∃ h : S, x ^ p + p * z ∣ h ^ (p ^ 5 * (degree p + 2) + degree p) ∧ (p : S) ∣ (h - x) ^
    (p ^ 4) := by
  obtain ⟨N, a, h⟩ := approximation hξ
  obtain ⟨b, c, hb, hc⟩ := scales D
  let A (j : ℕ) (y : PadicAlgCl p) := if y ∈ H (PadicAlgCl p) p (N j)
    then μ (b * D.t 3) * T y (a j y) else 0
  have hs (j : ℕ) (y : PadicAlgCl p) (hy : y ∉ H (PadicAlgCl p) p (N j)) :
      A j y = 0 := ite_eq_right hy
  have hpR : IsUnit (p : R) := by
    rw [← map_natCast μ]; exact IsLocalization.Away.algebraMap_isUnit _
  let v := ((unit_parameter D (x ^ p + p * z)).unit⁻¹).val
  have hv : (1 + μ (D.t 1) * μ (x ^ p + p * z)) * μ v = 1 := by
    rw [← map_mul, ← map_one μ, ← map_add, ← map_mul, IsUnit.mul_val_inv]
  have level (j : ℕ) :
      (∀ y, IsIntegral S (A j y)) ∧
      (∃ c : R, IsIntegral S c ∧
        (∑ y ∈ H (PadicAlgCl p) p (N j), A j y) - (p : R) * μ x = (p : R) * (μ (D.t 4) ^ 2 * c)) ∧
      (∀ n m l, m ≤ j → l ≤ j → N n ≤ m → N n ≤ l →
        ∀ y, IntegralBound S p n (A m y - A l y)) ∧
      (∀ n : ℕ, (n : ℝ) ≤ (degree p * speed p - 1) * N j - 2 * degree p →
        IntegralBound S p n (tuples (H (PadicAlgCl p) p (N j))
          (ι := Fin (degree p)) (Z.weight (μ v)) (A j))) := by
    have hj : 1 ≤ N j := (one_le_two.trans h.start).trans (h.mono.monotone (Nat.zero_le _))
    obtain ⟨B, _, _, _, _, hρ, U, ψ, φ, δ, _, σ, t, w, hU, hφ, hw, hw', hw''⟩ := hT (N j) hj
    let E : Subfield (PadicAlgCl p) := ⊤
    let i := (Subfield.topEquiv.symm.toRingHom.comp (algebraMap ℚ_[p] (PadicAlgCl p))).comp
      PadicInt.Coe.ringHom
    let C (m : ℕ) (l : δ) (y : PadicAlgCl p) : E :=
      ⟨twist (a m) (σ l).toAlgHom.toRingHom (t l) y, trivial⟩
    let w' (l : δ) := algebraMap S B (b * D.t 3) * w l
    rw [map_add, map_one, map_mul] at hU
    apply stage D h Z hZ x z (μ v) hξ hpR hv A hs j hρ U hU E i (fun r ↦ rfl) ψ
      (φ.comp E.subtype) hφ (by trivial) σ t C (fun _ _ _ _ ↦ rfl) w'
    · intro l
      unfold w'
      rw [map_mul, mul_assoc]
      exact isIntegral_algebraMap.mul (hw' _)
    · unfold w'
      rw [← mul_sum, hw, mul_one, ← map_mul, hb, map_natCast]
    · intro l
      refine ⟨algebraMap S B c * (algebraMap S B (D.t 3) * w l),
        isIntegral_algebraMap.mul (hw' _), ?_⟩
      have hh := congrArg (algebraMap S B) hc
      simp only [map_mul, map_pow, map_natCast] at hh
      unfold w'
      rw [map_mul]
      linear_combination (algebraMap S B (D.t 3) * w l) * hh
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
  refine radical_of_arrays D Z (d := degree p) (k := 4) x z A h.mono.monotone
    isIntegral_algebraMap isIntegral_algebraMap hv hs (fun j ↦ (level j).1)
    (fun j ↦ (level j).2.1) ?_ ?_
  · exact fun n ↦ ⟨N n, fun j hj l hl ↦ (level (max j l)).2.2.1 n j l
      (le_max_left _ _) (le_max_right _ _) hj hl⟩
  · intro n
    obtain ⟨k, hk⟩ := exists_nat_gt (((n : ℝ) + 2 * degree p) / (degree p * speed p - 1))
    rw [div_lt_iff₀ degree_speed, mul_comm (k : ℝ)] at hk
    filter_upwards [eventually_ge_atTop k] with j hj
    exact (level j).2.2.2 n (le_sub_iff_add_le.mpr (hk.le.trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hj.trans (h.mono.id_le _))) degree_speed.le)))

/-- The only input left in this reduction is an algebraic trace
formula for the Kummer tower of a unit. All congruence and limit
conditions have been proved, with k = 4 for every prime. -/
theorem approximation_of_trace (D : Kummer.Data p S) (R : Type v) [CommRing R] [Algebra S R]
    [IsLocalization.Away (p : S) R]
    (h : ∀ (Z : Roots p (PadicAlgCl p)) (u : Sˣ),
      ∃ T : PadicAlgCl p → PadicAlgCl p → R, TraceFormula D Z u.val T) :
    ScottishTwenty.Collision.AlgebraicApproximation p S := by
  obtain ⟨ξ, hξ⟩ := primitive_one p
  obtain ⟨Z, hZ⟩ := roots_exists ξ hξ
  refine ⟨4, fun x z ↦ ?_⟩
  obtain ⟨T, hT⟩ := h Z (unit_parameter D (x ^ p + p * z)).unit
  obtain ⟨y, hy, he⟩ := of_trace_formula D Z hξ hZ x z T hT
  exact ⟨y, ⟨_, hy⟩, he⟩

end ScottishTwenty.Fourier
end
