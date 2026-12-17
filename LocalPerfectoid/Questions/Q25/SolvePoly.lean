module

public import LocalPerfectoid.Questions.Q25.Solve
public import Mathlib.Algebra.MvPolynomial.CommRing

/-! # Simultaneous equations on polynomial coefficients at multiples of p -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Stable

open MvPolynomial

variable {σ I K : Type} [Fintype σ] [DecidableEq σ] [Fintype I] [Field K] [IsAlgClosed K]

/-- A common degree cutoff suffices to impose the coefficient equations in
all degrees. There is no requirement that the exponent be prime. -/
theorem solve_poly (D : MvPolynomial σ K) (R : I → MvPolynomial σ K)
    (M : I → I → MvPolynomial σ K) (p : ℕ) (hp : 2 ≤ p) :
    ∃ W : I → MvPolynomial σ K, ∀ i ν, (W i).coeff ν ^ p =
      (∑ j, D ^ (p - 2) * M i j * (R j - (p : MvPolynomial σ K) * W j)).coeff (p • ν) := by
  classical
  let N := max D.totalDegree (max (Finset.univ.sup fun j ↦ (R j).totalDegree)
    (Finset.univ.sup fun ij : I × I ↦ (M ij.1 ij.2).totalDegree))
  have hD : D.totalDegree ≤ N := le_max_left _ _
  have hR (j : I) : (R j).totalDegree ≤ N :=
    le_max_of_le_right (le_max_of_le_left (Finset.le_sup (f := fun j ↦ (R j).totalDegree)
      (Finset.mem_univ j)))
  have hM (i j : I) : (M i j).totalDegree ≤ N :=
    le_max_of_le_right (le_max_of_le_right
      (Finset.le_sup (f := fun ij : I × I ↦ (M ij.1 ij.2).totalDegree) (Finset.mem_univ (i, j))))
  let B := {d : σ →₀ ℕ // Finsupp.degree d ≤ N}
  let : Fintype B := (Finsupp.finite_of_degree_le N).fintype
  let A (i j : I) := D ^ (p - 2) * M i j
  let b (i : I × B) := (∑ j, A i.1 j * R j).coeff (p • i.2.val)
  let L (i j : I × B) := (A i.1 j.1 * (-(p : MvPolynomial σ K)) *
    monomial j.2.val 1).coeff (p • i.2.val)
  obtain ⟨w, hw⟩ := solve p hp b L
  let W (i : I) := ∑ t : B, monomial t.val (w (i, t))
  have hW (i : I) : (W i).totalDegree ≤ N := by
    refine totalDegree_finsetSum_le fun t _ ↦ (totalDegree_monomial_le _ _).trans ?_
    exact t.property
  have hdeg (i : I) :
      (∑ j, A i j * (R j - (p : MvPolynomial σ K) * W j)).totalDegree ≤ p * N := by
    apply totalDegree_finsetSum_le
    intro j _
    have h₁ : (A i j).totalDegree ≤ (p - 2) * N + N :=
      (totalDegree_mul _ _).trans (Nat.add_le_add
        ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hD)) (hM i j))
    have h₂ : (R j - (p : MvPolynomial σ K) * W j).totalDegree ≤ N := by
      refine (totalDegree_sub _ _).trans (max_le (hR j) ?_)
      rw [← map_natCast (C : K →+* MvPolynomial σ K)]
      exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact hW j)
    refine (totalDegree_mul _ _).trans ((Nat.add_le_add h₁ h₂).trans ?_)
    rw [Nat.sub_mul]
    have := Nat.mul_le_mul_right N hp
    omega
  refine ⟨W, fun i ν ↦ ?_⟩
  by_cases hν : Finsupp.degree ν ≤ N
  · let d : B := ⟨ν, hν⟩
    have hcoeff : (W i).coeff ν = w (i, d) := by
      unfold W
      rw [coeff_sum, Finset.sum_eq_single_of_mem d (Finset.mem_univ d)]
      · simp [coeff_monomial, d]
      · intro t _ ht
        rw [coeff_monomial, ite_eq_right (fun h ↦ ht (Subtype.ext h))]
    rw [hcoeff, hw, Fintype.sum_prod_type]
    unfold b L
    rw [coeff_sum, ← Finset.sum_add_distrib, coeff_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (A i j * R j).coeff (p • ν) +
      ∑ t : B, (A i j * (-(p : MvPolynomial σ K)) * monomial t.val 1).coeff (p • ν) *
        w (j, t) = (A i j * (R j - (p : MvPolynomial σ K) * W j)).coeff (p • ν)
    have add (x y : MvPolynomial σ K) :
        (x + y).coeff (p • ν) = x.coeff (p • ν) + y.coeff (p • ν) :=
      map_add (lcoeff K (p • ν)) x y
    rw [sub_eq_add_neg, ← neg_mul, mul_add, add, ← mul_assoc]
    congr 1
    unfold W
    rw [Finset.mul_sum, coeff_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [show monomial t.val (w (j, t)) = C (w (j, t)) * monomial t.val 1 by
      rw [C_mul_monomial, mul_one], mul_left_comm, coeff_C_mul, mul_comm]
  · have ha : (W i).coeff ν = 0 := coeff_eq_zero_of_totalDegree_lt
      ((hW i).trans_lt (lt_of_not_ge hν))
    rw [ha, zero_pow (by omega : p ≠ 0)]
    symm
    apply coeff_eq_zero_of_totalDegree_lt
    rw [← Finsupp.degree_apply, map_nsmul, smul_eq_mul]
    exact (hdeg i).trans_lt (Nat.mul_lt_mul_of_pos_left (lt_of_not_ge hν) (by omega))

end ScottishTwentyFive.Eventual.Stable
end
