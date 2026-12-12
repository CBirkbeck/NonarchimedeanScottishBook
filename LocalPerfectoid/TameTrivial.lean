module

public import Mathlib.Analysis.Normed.Field.Ultra
public import Mathlib.Analysis.Normed.Ring.Finite
public import Mathlib.FieldTheory.Minpoly.Field

@[expose] public section

/-!
# The perfect core of a field with tame value group is trivially valued

For every element admitting all iterated `p`-th roots the numerator of its valuation is
divisible by every power of `p`. No nonzero topologically nilpotent element can be
algebraic over this core.
-/

open Polynomial

namespace ScottishBookTame

variable {K : Type*} [NormedField K] (p : ℕ) [Fact p.Prime] (t : K)
  (ht : 0 < ‖t‖) (ht' : ‖t‖ < 1) (E : Subfield K)
  (hv : ∀ a ∈ E, a ≠ 0 → ∃ e : ℕ, e.Coprime p ∧ ∃ m : ℤ, ‖a‖ ^ e = ‖t‖ ^ m)

include ht ht' hv

theorem norm_perfect_core (a : E) (ha : a ≠ 0) (h : ∀ n : ℕ, ∃ b : E, b ^ (p ^ n) = a) :
    ‖(a : K)‖ = 1 := by
  obtain ⟨e, he, m, hm⟩ := hv a a.property (fun h0 => ha (Subtype.ext h0))
  have he0 : e ≠ 0 := by
    rintro rfl
    exact (Fact.out : Nat.Prime p).ne_one ((Nat.coprime_zero_left _).mp he)
  have hm0 : m = 0 := by
    let n := m.natAbs
    obtain ⟨b, hb⟩ := h n
    have hb0 : b ≠ 0 := by
      rintro rfl
      rw [zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)] at hb
      exact ha hb.symm
    obtain ⟨f, hf, k, hk⟩ := hv b b.property (fun h0 => hb0 (Subtype.ext h0))
    have hba : (b : K) ^ (p ^ n) = (a : K) := congrArg Subtype.val hb
    have hmk : m * (f : ℤ) = k * ((p ^ n * e : ℕ) : ℤ) := by
      apply (zpow_right_inj₀ ht ht'.ne).mp
      rw [zpow_mul, zpow_natCast, ← hm, ← hba, norm_pow, ← pow_mul,
        zpow_mul, zpow_natCast, ← hk, ← pow_mul, ← pow_mul, Nat.mul_comm f, Nat.mul_assoc]
    have habs := congrArg Int.natAbs hmk
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at habs
    have hdiv : p ^ n ∣ n := by
      apply (hf.symm.pow_left n).dvd_of_dvd_mul_right
      rw [show n = m.natAbs from rfl, habs]
      exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    apply Int.natAbs_eq_zero.mp
    by_contra hne
    exact (Nat.lt_pow_self (n := n) (Fact.out : p.Prime).one_lt).not_ge
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdiv)
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one he0).mp
  rw [hm, hm0, zpow_zero, one_pow]

variable [IsUltrametricDist K]

/-- The minimal polynomial of a nonzero topologically nilpotent element over a
field with tame value group must have a coefficient outside the perfect core. -/
theorem tame_trivial (x : K) (ha : IsAlgebraic E x)
    (h : ∀ j n : ℕ, ∃ b : E, b ^ (p ^ n) = (minpoly E x).coeff j)
    (hx : 0 < ‖x‖) (hx' : ‖x‖ < 1) : False := by
  let P := minpoly E x
  let f := fun i => (P.coeff i : K) * x ^ i
  have hsum : ∑ i ∈ P.support, f i = 0 := by
    have hroot : aeval x P = 0 := minpoly.aeval E x
    rw [P.as_sum_support_C_mul_X_pow] at hroot
    simp only [map_sum, map_mul, aeval_C, map_pow, aeval_X] at hroot
    exact hroot
  have hnorm : ∀ i ∈ P.support, ‖f i‖ = ‖x‖ ^ i := by
    intro i hi
    have hc := norm_perfect_core p t ht ht' E hv (P.coeff i) (mem_support_iff.mp hi) (h i)
    simp only [f, norm_mul, norm_pow, hc, one_mul]
  have hpair : Set.Pairwise (P.support : Set ℕ) (fun i j => ‖f i‖ ≠ ‖f j‖) := by
    intro i hi j hj hij
    rw [hnorm i hi, hnorm j hj]
    exact (pow_right_strictAnti₀ hx hx').injective.ne hij
  have hne : P.support.Nonempty := support_nonempty.mpr (minpoly.ne_zero ha.isIntegral)
  obtain ⟨i, hi, hi'⟩ := Finset.exists_mem_eq_sup' hne (fun i => ‖f i‖)
  have he := IsUltrametricDist.norm_sum_eq_sup'_of_pairwise_ne hne hpair
  rw [hsum, norm_zero, hi', hnorm i hi] at he
  exact (pow_pos hx i).ne he

end ScottishBookTame
