module
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Basic

/-! # Overlap of monic reductions in independent variables -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordinary.Monic
open MvPolynomial

variable {A ι : Type} [CommRing A]

def wt (m : ι →₀ ℕ) := m.sum fun _ e ↦ e

def M (m : ι →₀ ℕ) : MvPolynomial ι A := monomial m 1

lemma wt_add (m : ι →₀ ℕ) (i : ι) (d : ℕ) :
    wt (m + Finsupp.single i d) = wt m + d := by
  unfold wt
  rw [Finsupp.sum_add_index' (by simp) (by simp), Finsupp.sum_single_index (by simp)]

lemma M_add (m : ι →₀ ℕ) (i : ι) (d : ℕ) :
    M (A := A) (m + Finsupp.single i d) = M m * X i ^ d := by
  rw [X_pow_eq_monomial, M, M, monomial_mul_monomial, one_mul]

lemma M_mul_lt {d : ℕ} (p : MvPolynomial ι A) (hp : p.totalDegree < d) (m : ι →₀ ℕ) :
    (M m * p).totalDegree < wt m + d :=
  (totalDegree_mul _ _).trans_lt (Nat.add_lt_add_of_le_of_lt
    (totalDegree_monomial_le m 1) hp)

lemma expand (p : MvPolynomial ι A) :
    p = ∑ m ∈ p.support, p.coeff m • M m := by
  simp only [M, smul_monomial, smul_eq_mul, mul_one]
  exact as_sum p

variable {d n : ℕ} (Q : ι → (MvPolynomial ι A)) (hq : ∀ i, (Q i).totalDegree < d)
    (g : (MvPolynomial ι A) →ₗ[A] (MvPolynomial ι A))
    (hg : ∀ (i : ι) (p : (MvPolynomial ι A)), p.totalDegree < n → g (p * X i ^ d) = g (p * Q i))

include hq hg in
/-- Two reductions of one monomial agree after the reductions already
constructed in smaller degrees. -/
lemma diamond {m l : ι →₀ ℕ} {i j : ι} (he : m + Finsupp.single i d = l + Finsupp.single j d)
    (hm : wt m ≤ n) : g (M m * Q i) = g (M l * Q j) := by
  classical
  by_cases h : i = j
  · subst j
    rw [add_right_cancel he]
  have hl : Finsupp.single j d ≤ m := by
    apply Finsupp.single_le_iff.mpr
    have hu := DFunLike.congr_fun he j
    simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne (Ne.symm h),
      Finsupp.single_eq_same, add_zero] at hu
    exact hu.symm ▸ Nat.le_add_left _ _
  obtain ⟨t, ht⟩ := exists_add_of_le hl
  rw [add_comm] at ht
  subst m
  rw [wt_add] at hm
  have he' : l = t + Finsupp.single i d :=
    add_right_cancel (he.symm.trans (add_right_comm _ _ _))
  rw [he', M_add, M_add, mul_right_comm, mul_right_comm (M t) (X i ^ d)]
  rw [hg _ _ ((M_mul_lt _ (hq i) t).trans_le hm),
    hg _ _ ((M_mul_lt _ (hq j) t).trans_le hm), mul_right_comm]

include hq hg in
lemma choose_value (hfix : ∀ m : ι →₀ ℕ, (∀ i, m i < d) → g (M (A := A) m) = M (A := A) m)
    (z : ι →₀ ℕ) :
    ∃ y : (MvPolynomial ι A), ((∀ i, z i < d) → y = M z) ∧ (wt z < n + d → y = g (M z)) ∧
      ∀ (m : ι →₀ ℕ) (i : ι), z = m + Finsupp.single i d → wt m ≤ n → y = g (M m * Q i) := by
  by_cases h : ∀ i, z i < d
  · refine ⟨M z, fun _ ↦ rfl, fun _ ↦ (hfix z h).symm, ?_⟩
    intro m i he
    subst z
    have hi := h i
    rw [Finsupp.add_apply, Finsupp.single_eq_same] at hi
    omega
  push Not at h
  obtain ⟨i, hi⟩ := h
  obtain ⟨l, hl⟩ := exists_add_of_le (Finsupp.single_le_iff.mpr hi)
  rw [add_comm] at hl
  subst z
  refine ⟨g (M l * Q i), ?_, ?_, ?_⟩
  · exact fun ht ↦ (not_lt_of_ge hi (ht i)).elim
  · rw [wt_add, M_add]
    intro hw
    exact (hg _ _ ((show (M (A := A) l).totalDegree ≤ wt l from
      totalDegree_monomial_le _ _).trans_lt (by omega))).symm
  · intro m j he hm
    exact (diamond Q hq g hg he.symm hm).symm

end ScottishTwenty.Ordinary.Monic
end
