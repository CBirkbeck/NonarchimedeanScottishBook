module
public import LocalPerfectoid.Questions.Q20.KummerTrace
public import LocalPerfectoid.Questions.Q20.Fold
import Mathlib.Tactic.Ring

/-! # Splitting an explicit Kummer trace over an arbitrary scalar ring -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Kummer

open Finset Algebra Polynomial

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K]
    {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]

omit hp in
/-- Splitting on a power basis works with zero divisors downstairs and
without injectivity or flatness of the evaluation map. -/
theorem trace_evaluations [Algebra A C] (b : PowerBasis A C) (hd : b.dim = p)
    {u : A} (hu : b.gen ^ p = algebraMap A C u) (g : A →+* B)
    (f : Fin p → C →+* B) (hf : ∀ i x, f i (algebraMap A C x) = g x)
    (hs : ∀ r : ℕ, 0 < r → r < p → ∑ i, f i b.gen ^ r = 0) (x : C) :
    g (trace A C x) = ∑ i, f i x := by
  have monomial (a : A) (r : ℕ) (hr : r < p) :
      g (trace A C (a • b.gen ^ r)) = ∑ i, f i (a • b.gen ^ r) := by
    by_cases h : r = 0
    · rw [h, pow_zero, Algebra.smul_def, mul_one, trace_scalar b hd, map_mul, map_natCast]
      simp [hf, nsmul_eq_mul]
    rw [map_smul, smul_eq_mul, trace_pow_zero b hd hu (Nat.pos_of_ne_zero h) hr, mul_zero, map_zero]
    simp only [Algebra.smul_def, map_mul, map_pow, hf, ← mul_sum, hs r (Nat.pos_of_ne_zero h) hr,
      mul_zero]
  rw [← b.basis.sum_repr x, map_sum, map_sum]
  simp_rw [map_sum, b.basis_eq_pow]
  rw [sum_comm (s := univ (α := Fin p))]
  exact sum_congr rfl fun i _ ↦ monomial _ _ (hd ▸ i.isLt)

variable {ξ : K} (φ : K →+* B) (hξ : IsPrimitiveRoot ξ p)

omit hp in
include hξ in
theorem root_sum (z : B) (r : ℕ) (hr : 0 < r) (hlt : r < p) :
    ∑ j : Fin p, ((φ ξ) ^ j.val * z) ^ r = 0 := by
  have he : ∑ j ∈ range p, (ξ ^ r) ^ j = 0 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr (hξ.pow_ne_one_of_pos_of_lt hr.ne' hlt))
    rw [geom_sum_mul, zero_mul, ← pow_mul, mul_comm, pow_mul, hξ.pow_eq_one, one_pow, sub_self]
  rw [sum_congr rfl (g := fun j : Fin p ↦ φ ((ξ ^ r) ^ j.val) * z ^ r)
      (fun j _ ↦ by rw [mul_pow, ← pow_mul, mul_comm j.val, map_pow, map_pow, pow_mul]),
      ← sum_mul, ← map_sum, Fin.sum_univ_eq_sum_range, he, map_zero, zero_mul]

namespace Data
variable {L : Type*} [CommRing L] (ψ : L →+* A) (u : Lˣ)

omit hp in
theorem root_equation (g : A →+* B) (z : B) (hz : z ^ p = g (ψ u.val)) :
    eval₂ g z (X ^ p - Polynomial.C (ψ u.val)) = 0 := by
  rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, hz, sub_self]

def ev (g : A →+* B) (z : B) (hz : z ^ p = g (ψ u.val)) : full p ψ u →+* B :=
  AdjoinRoot.lift g z (root_equation ψ u g z hz)

omit hp in
theorem ev_base (g : A →+* B) (z : B) (hz : z ^ p = g (ψ u.val)) (a : A) :
    ev ψ u g z hz (algebraMap A (full p ψ u) a) = g a :=
  AdjoinRoot.lift_of _

omit hp in
theorem ev_gen (g : A →+* B) (z : B) (hz : z ^ p = g (ψ u.val)) :
    ev ψ u g z hz (generator p ψ u) = z :=
  AdjoinRoot.lift_root _

include hξ
omit hp in
lemma split_eq (g : A →+* B) (z : B) (hz : z ^ p = g (ψ u.val)) (i : Fin p) :
    (φ ξ ^ i.val * z) ^ p = g (ψ u.val) := by
  rw [mul_pow, ← pow_mul, mul_comm i.val, pow_mul, ← map_pow, hξ.pow_eq_one, map_one, one_pow,
    one_mul, hz]

def split (g : A →+* B) (z : B) (hz : z ^ p = g (ψ u.val)) (i : Fin p) : full p ψ u →+* B :=
  ev ψ u g _ (split_eq φ hξ ψ u g z hz i)

theorem split_trace [Nontrivial A] (g : A →+* B) (z : B) (hz : z ^ p = g (ψ u.val))
    (x : full p ψ u) :
    g (trace A (full p ψ u) x) = ∑ i, split φ hξ ψ u g z hz i x := by
  let b := AdjoinRoot.powerBasis' (monic_X_pow_sub_C (ψ u.val) hp.out.ne_zero)
  apply trace_evaluations b (natDegree_X_pow_sub_C _) (generator_pow ψ u) g _
    (fun _ a ↦ ev_base _ _ _ _ _ a)
  intro r hr hl
  change ∑ i, ev ψ u g _ (split_eq φ hξ ψ u g z hz i) (generator p ψ u) ^ r = 0
  simp only [ev_gen]
  exact root_sum φ hξ z r hr hl

end Data
end ScottishTwenty.Kummer
end
