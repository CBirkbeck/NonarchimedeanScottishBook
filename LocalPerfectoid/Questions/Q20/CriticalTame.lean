module
public import LocalPerfectoid.Questions.Q20.CriticalPerfectoid

/-! # The tame conditions from critical sections and their multiplicities -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Critical
open Polynomial

variable {S T I : Type} [CommRing S] [CommRing T] [Fintype I]
    {F : S[X]} {a : I → S} {n : I → ℕ} {c : S}

/-- The derivative determines the tame index and residual unit after the
specified order of vanishing in the original polynomial is known. -/
lemma regular (ha : ∀ i j, i ≠ j → IsUnit (a i - a j)) (hc : IsUnit c)
    (hd : F.derivative = C c * ∏ i, (X - C (a i)) ^ n i)
    (i : I) (U : S[X]) (hu : F - C (F.eval (a i)) = (X - C (a i)) ^ (n i + 1) * U) :
    IsUnit (↑(n i + 1 : ℕ) : S) ∧ IsUnit (U.eval (a i)) := by
  classical
  let b := X - C (a i)
  let V := ∏ j ∈ Finset.univ.erase i, (X - C (a j)) ^ n j
  have hu' := congrArg derivative hu
  rw [map_sub, derivative_C, sub_zero, derivative_mul, derivative_X_sub_C_pow,
    Nat.add_sub_cancel, hd, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)] at hu'
  have h : C c * V = C (↑(n i + 1 : ℕ) : S) * U + b * U.derivative := by
    apply ((monic_X_sub_C (a i)).pow (n i)).isRegular.1
    change C c * (b ^ n i * V) = C (↑(n i + 1 : ℕ) : S) * b ^ n i * U + b ^ (n i + 1) *
      U.derivative at hu'
    rw [pow_succ] at hu'
    change b ^ n i * _ = b ^ n i * _
    linear_combination hu'
  have he := congrArg (eval (a i)) h
  simp only [b, V, eval_add, eval_mul, eval_C, eval_sub, eval_X, sub_self, zero_mul, add_zero,
    eval_prod, eval_pow] at he
  rw [← IsUnit.mul_iff, ← he]
  exact hc.mul (IsUnit.prod_iff.mpr fun j hj ↦
    (ha i j (Finset.mem_erase.mp hj).1.symm).pow _)

theorem prepare (hF : F.Monic) (ha : ∀ i j, i ≠ j → IsUnit (a i - a j))
    (hc : IsUnit c) (hd : F.derivative = C c * ∏ i, (X - C (a i)) ^ n i)
    (hv : ∀ i, (X - C (a i)) ^ (n i + 1) ∣ F - C (F.eval (a i)))
    (φ : S →+* T) (t : I → T) (ht : ∀ i, t i ^ (n i + 1) = φ (-F.eval (a i))) :
    ∃ D : Data T I, D.F = F.map φ := by
  choose U hU using hv
  have h := fun i ↦ regular ha hc hd i (U i) (hU i)
  refine ⟨⟨F.map φ, hF.map _, fun i ↦ φ (a i), t, n, fun i ↦ (U i).map φ,
    ?_, ?_, ?_, ?_, φ c, hc.map φ, ?_⟩, rfl⟩
  · intro i
    rw [ht, map_neg, map_neg, sub_neg_eq_add]
    have he := congrArg (Polynomial.map φ) (hU i)
    rw [Polynomial.map_sub, map_C, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
      map_X, map_C] at he
    exact (sub_eq_iff_eq_add.mp he)
  · intro i j hij
    rw [← map_sub]
    exact (ha i j hij).map _
  · intro i
    rw [← map_natCast φ]
    exact (h i).1.map _
  · intro i
    rw [eval_map_apply]
    exact (h i).2.map _
  · simp only [derivative_map, hd, Polynomial.map_mul, map_C, Polynomial.map_prod,
      Polynomial.map_pow, Polynomial.map_sub, map_X]

end ScottishTwenty.Critical
end
