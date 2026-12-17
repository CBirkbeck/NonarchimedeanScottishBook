module

public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import TauCeti.RingTheory.IntegralClosure.ExtendAlgHom

/-! # Simultaneous power equations with linear error -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Stable

open MvPolynomial

variable {I : Type} [Fintype I] {K : Type} [Field K]

/-- Substitution by pure powers minus linear forms is finite.
The monomials with all exponents below the power span by degree descent. -/
theorem power_finite (p : ℕ) (hp : 1 < p) (M : I → I → K) :
    Module.Finite (Algebra.adjoin K (Set.range (fun i : I ↦ (X i : MvPolynomial I K) ^ p -
      ∑ j, C (M i j) * X j))) (MvPolynomial I K) := by
  classical
  let R := MvPolynomial I K
  let Z (i : I) : R := X i ^ p - ∑ j, C (M i j) * X j
  let S := Algebra.adjoin K (Set.range Z)
  let P (d : I → ℕ) : R := ∏ i, X i ^ d i
  let A := Set.range (fun a : I → Fin p ↦ P (fun i ↦ (a i).val))
  let V := Submodule.span S A
  let δ (j : I) (k : ℕ) (i : I) := if i = j then k else 0
  have hd (d : I → ℕ) (j : I) (k : ℕ) : P (d + δ j k) = P d * X j ^ k := by
    simp only [P, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_eq_single_of_mem j (Finset.mem_univ _)]
    · simp [δ]
    · intro i _ hij
      simp [δ, hij]
  have hs (d : I → ℕ) (j : I) (k : ℕ) :
      ∑ i, (d + δ j k) i = (∑ i, d i) + k := by simp [δ, Finset.sum_add_distrib]
  have hC (a : K) (x : R) (hx : x ∈ V) : C a * x ∈ V :=
    V.smul_mem (algebraMap K S a) hx
  have hP : ∀ n : ℕ, ∀ d : I → ℕ, ∑ i, d i = n → P d ∈ V := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro d hn
      by_cases h : ∀ i, d i < p
      · exact Submodule.subset_span ⟨fun i ↦ ⟨d i, h i⟩, rfl⟩
      obtain ⟨j, hj⟩ := not_forall.mp h
      let e (i : I) := d i - δ j p i
      have de : d = e + δ j p := by
        ext i
        by_cases hi : i = j
        · subst i
          simp [e, δ, Nat.sub_add_cancel (le_of_not_gt hj)]
        · simp [e, δ, hi]
      rw [de, hs] at hn
      rw [de, hd, show (X j : MvPolynomial I K) ^ p = Z j + ∑ l, C (M j l) * X l from
        (sub_add_cancel _ _).symm, mul_add, Finset.mul_sum]
      apply V.add_mem
      · rw [mul_comm]
        exact V.smul_mem (⟨Z j, Algebra.subset_adjoin ⟨j, rfl⟩⟩ : S)
          (ih (∑ i, e i) (by omega) e rfl)
      · apply V.sum_mem
        intro l _
        rw [mul_left_comm]
        apply hC
        have H := ih ((∑ i, e i) + 1) (by omega) (e + δ l 1) (hs e l 1)
        rwa [hd, pow_one] at H
  have hV : V = ⊤ := by
    apply top_unique
    intro f h
    clear h
    induction f using MvPolynomial.induction_on' with
    | monomial d a =>
      rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
      exact hC a _ (hP _ d rfl)
    | add _ _ hf hg => exact V.add_mem hf hg
  apply Module.Finite.of_fg_top
  change (⊤ : Submodule S R).FG
  rw [← hV]
  exact Submodule.fg_span (Set.finite_range _)

/-- Over an algebraically closed field, arbitrary simultaneous power equations
with affine linear right hand sides have a solution in every characteristic. -/
theorem solve [IsAlgClosed K] (p : ℕ) (hp : 1 < p) (b : I → K) (M : I → I → K) :
    ∃ w : I → K, ∀ i, (w i) ^ p = b i + ∑ j, M i j * w j := by
  let R := MvPolynomial I K
  let Z (i : I) : R := X i ^ p - ∑ j, C (M i j) * X j
  let S := Algebra.adjoin K (Set.range Z)
  let : Module.Finite S R := power_finite p hp M
  have hZ : AlgebraicIndependent K Z :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite K Z
      (MvPolynomial.algebraicIndependent_X I K).cardinalMk_le_trdeg).1
  let f : S →+* K := (eval b).comp hZ.aevalEquiv.symm.toRingHom
  obtain ⟨g, hg⟩ := (algebraMap S R).exists_ringHom_comp_eq_of_isIntegral f
    (fun _ ↦ Algebra.IsIntegral.isIntegral _) (by
      rw [(RingHom.injective_iff_ker_eq_bot _).mp
        (show Function.Injective (algebraMap S R) from Subtype.val_injective)]
      exact bot_le)
  have he (y : R) : g (aeval Z y) = eval b y := by
    rw [← hZ.algebraMap_aevalEquiv]
    change (g.comp (algebraMap S R)) (hZ.aevalEquiv y) = _
    rw [hg]
    change eval b (hZ.aevalEquiv.symm (hZ.aevalEquiv y)) = _
    rw [AlgEquiv.symm_apply_apply]
  have hc (a : K) : g (C a) = a := by
    change g (algebraMap K R a) = a
    simpa only [aeval_C, eval_C] using he (C a)
  refine ⟨fun i ↦ g (X i), fun i ↦ ?_⟩
  have h := he (X i)
  rw [aeval_X, eval_X] at h
  simpa only [Z, map_sub, map_pow, map_sum, map_mul, hc, sub_eq_iff_eq_add] using h

end ScottishTwentyFive.Eventual.Stable
end
