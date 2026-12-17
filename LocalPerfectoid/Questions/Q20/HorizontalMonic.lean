module
public import Mathlib.RingTheory.IntegralClosure.Algebra.Ideal
public import Mathlib.Algebra.Polynomial.Expand

/-! # Monic equations with simultaneous vanishing over the closed fibre

The integral-over-an-ideal theorem gives an equation for a power of b.
Substitution and multiplication by X produce an equation of positive
degree, including when the annihilating power or original degree is zero.
-/

@[expose] public section
noncomputable section

namespace ScottishTwenty.Ordinary
open Polynomial

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] [Algebra.IsIntegral A B]

/-- Every root of this equation, in any A-algebra, lies in the radical
of the extension of q. Finiteness of B is not required. -/
theorem horizontal_monic [Nontrivial A] (q : Ideal A) (b : B) {m : ℕ}
    (hb : b ^ m ∈ q.map (algebraMap A B)) :
    ∃ F : A[X], F.Monic ∧ 0 < F.natDegree ∧ aeval b F = 0 ∧
      ∀ (P : Type) [CommRing P] [Algebra A P] (x : P), aeval x F = 0 →
        x ∈ (q.map (algebraMap A P)).radical := by
  have hpow : b ^ (m + 1) ∈ q.map (algebraMap A B) := by
    rw [pow_succ]
    exact Ideal.mul_mem_right _ _ hb
  obtain ⟨Q, hQ, hb', hcoeff⟩ := exists_monic_aeval_eq_zero_forall_mem_of_mem_map hpow
  have hM : (Q.comp (X ^ (m + 1))).Monic := hQ.comp (monic_X_pow _)
    (by rw [natDegree_X_pow]; exact Nat.succ_ne_zero _)
  refine ⟨Q.comp (X ^ (m + 1)) * X, hM.mul monic_X, ?_, ?_, ?_⟩
  · rw [natDegree_mul_X hM.ne_zero]
    exact Nat.succ_pos _
  · rw [map_mul, aeval_comp, map_pow, aeval_X, hb', zero_mul]
  intro P _ _ x hx
  let φ := Ideal.Quotient.mk (q.map (algebraMap A P))
  have hm : Q.map (φ.comp (algebraMap A P)) = X ^ Q.natDegree := by
    ext i
    rw [coeff_map, coeff_X_pow]
    split
    · subst i; rw [hQ.coeff_natDegree, map_one]
    · exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ (hcoeff _ ‹_›))
  rw [aeval_def] at hx
  have h := congrArg φ hx
  rw [Polynomial.hom_eval₂, ← eval_map, Polynomial.map_mul, Polynomial.map_comp, hm,
    Polynomial.map_pow, map_X, eval_mul, eval_comp, eval_pow, eval_pow, eval_X, eval_X,
    map_zero] at h
  refine ⟨(m + 1) * Q.natDegree + 1, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  rw [map_pow, pow_succ, pow_mul]
  exact h

end ScottishTwenty.Ordinary
end
