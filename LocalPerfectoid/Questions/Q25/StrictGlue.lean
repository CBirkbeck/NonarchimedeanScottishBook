module

public import LocalPerfectoid.Questions.Q25.StrictFamily
public import TauCeti.Analysis.Normed.Group.Quotient
import TauCeti.RingTheory.Ideal.MinimalPrime.Basic

/-! # Combining strict generators from the irreducible components -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Stable

open Function TauCeti TauCeti.Huber TauCeti.MvPowerSeries
open _root_.MvPowerSeries

variable {K A : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [CommRing A] [Algebra K A] [Nontrivial A] [IsReduced A]
    (hA : IsAffinoidAlgebra K A) {n : ℕ} (π : ↥(Disc.Tate (Fin n) K) →ₐ[K] A)

local notation "s" => supSeminorm K
local notation "T" => Disc.Tate (Fin n) K

include hA in
omit [Nontrivial A] [IsReduced A] in
theorem sum_le {I : Type} [Fintype I] (a : I → A) (δ : ℝ) (hδ : 0 ≤ δ) (h : ∀ i, s (a i) ≤ δ) :
    s (∑ i, a i) ≤ δ := by
  classical
  have aux (v : Finset I) : s (∑ i ∈ v, a i) ≤ δ := by
    induction v using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty, supSeminorm_zero] using hδ
    | insert i v hi ih =>
      rw [Finset.sum_insert hi]
      exact (hA.supSeminorm_add_le _ _).trans (max_le (h i) ih)
  exact aux _

include hA in
theorem glue (H : ∀ j : minimalPrimes A,
    IntegralGenerators ((Ideal.Quotient.mkₐ K j.val).comp π)) : IntegralGenerators π := by
  have := hA.isNoetherianRing
  let := (minimalPrimes.finite_of_isNoetherianRing A).fintype
  choose I hI a ha hs using H
  let J := Σ j, I j
  let u (j : minimalPrimes A) := (Ideal.Quotient.mkₐ K j.val).comp π
  let m (j : minimalPrimes A) := Ideal.Quotient.mk j.val
  let R (v : J → T) (x : A) := ∀ j, ∑ i, u j (v ⟨j, i⟩) * a j i = m j x
  apply pullback π R
  · intro j
    simp
  · intro v w x y h k j
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, h j, k j]
  · intro c v x h j
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum, h j]
    rfl
  · intro v x y h k
    apply Ideal.injective_pi_quotient_mk_minimalPrimes A
    funext j
    exact (h j).symm.trans (k j)
  · intro v x h hv
    obtain ⟨L, hL, he⟩ := hA.exists_mem_minimalPrimes_supSeminorm_eq x
    let j : minimalPrimes A := ⟨L, hL⟩
    have hB := hA.quotient L
    rw [← he, ← h j]
    apply sum_le hB _ _ zero_le_one
    intro i
    have hl := isAffinoidAlgebra_tate.supSeminorm_map_le hB (u j) (v ⟨j, i⟩)
    rw [supSeminorm_eq_norm] at hl
    exact (hB.supSeminorm_mul_le _ _).trans
      ((mul_le_of_le_one_right (supSeminorm_nonneg _) (ha j i)).trans
        (hl.trans ((norm_le_pi_norm v _).trans hv)))
  · intro x hx
    choose w hw he using fun j ↦ hs j (m j x) ((hA.supSeminorm_map_le (hA.quotient j.val)
      (Ideal.Quotient.mkₐ K j.val) x).trans hx)
    exact ⟨fun i ↦ w i.1 i.2, fun j ↦ he j,
      (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun i ↦ hw _ _)⟩

end ScottishTwentyFive.Eventual.Stable
end
