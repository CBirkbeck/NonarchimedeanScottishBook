module

public import LocalPerfectoid.Questions.Q33.RootPower

/-! # Approximate Frobenius on sums and on root powers -/

@[expose] public section
noncomputable section
namespace ScottishThirtyThree.Roots
open IsUltrametricDist Finset

variable (p : ℕ) [hp : Fact p.Prime]

/-- Combine finitely many approximations at a common scale, without
paying a factor depending on their number. -/
theorem approx_sum {L : Type} [NormedCommRing L] [IsUltrametricDist L]
    (hpow : ∀ x : L, ‖x ^ p‖ = ‖x‖ ^ p) (h : ‖(p : L)‖ ≤ 1)
    {ι : Type} (s : Finset ι) (a : ι → L) {r : ℝ} (hr : 0 ≤ r)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ r)
    (hb : ∀ i ∈ s, ∃ y : L, ‖y ^ p - a i‖ ≤ ‖(p : L)‖ * r) :
    ∃ y : L, ‖y ^ p - ∑ i ∈ s, a i‖ ≤ ‖(p : L)‖ * r := by
  classical
  have hc := mul_nonneg (norm_nonneg (p : L)) hr
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact ⟨0, by rw [sum_empty, zero_pow hp.out.ne_zero, sub_zero, norm_zero]; exact hc⟩
  choose! b he using hb
  obtain ⟨j, hj, hj'⟩ := exists_max_image s (fun i ↦ ‖b i‖) hs
  have hl : ‖b j‖ ^ p ≤ r := by
    rw [← hpow]
    have hu := norm_add_le_max (b j ^ p - a j) (a j)
    rw [sub_add_cancel] at hu
    exact hu.trans (max_le ((he j hj).trans (mul_le_of_le_one_left hr h)) (ha j hj))
  have hm := (mixed_sum p s b (norm_nonneg _) hj').trans
    (mul_le_mul_of_nonneg_left hl (norm_nonneg _))
  refine ⟨∑ i ∈ s, b i, ?_⟩
  have ht := norm_add_le_max ((∑ i ∈ s, b i) ^ p - ∑ i ∈ s, b i ^ p)
    ((∑ i ∈ s, b i ^ p) - ∑ i ∈ s, a i)
  rw [sub_add_sub_cancel] at ht
  exact ht.trans (max_le hm (by rw [← sum_sub_distrib]
                                exact norm_sum_le_of_forall_le_of_nonneg hc he))

variable (A : Type) [NormedCommRing A] [NormOneClass A] [IsUltrametricDist A]

omit [IsUltrametricDist A] in
theorem gauss_basis (r : Index p) :
    gauss p A (powerBasis p A r) = ‖(p : A)‖ ^ r.val := by
  simpa only [one_smul, norm_one, one_mul] using gauss_mono p A 1 r

omit [NormOneClass A] [IsUltrametricDist A] in
theorem root_basis (r : Index p) : ∃ y : D0 p A, y ^ p = powerBasis p A r := by
  obtain ⟨n, i, rfl⟩ := exists_slot p r
  refine ⟨u p A (n + 1) ^ i.val, ?_⟩
  rw [← pow_mul, Nat.mul_comm, pow_mul, u_pow, powerBasis_slot]

variable (h : 0 < ‖(p : A)‖) (h' : ‖(p : A)‖ ≤ 1)
  (ha : ∀ a : A, ∃ y : D0 p A, gauss p A (y ^ p - algebraMap A _ a) ≤ ‖(p : A)‖ * ‖a‖)

include h ha in
theorem approx_mono (a : A) (r : Index p) :
    ∃ y : D0 p A, gauss p A (y ^ p - a • powerBasis p A r) ≤
      ‖(p : A)‖ * gauss p A (a • powerBasis p A r) := by
  obtain ⟨z, hz⟩ := ha a
  obtain ⟨t, ht⟩ := root_basis p A r
  refine ⟨z * t, ?_⟩
  rw [mul_pow, ht, Algebra.smul_def, ← sub_mul, ← Algebra.smul_def a (powerBasis p A r), gauss_mono,
    ← mul_assoc]
  exact (gauss_mul p A h _ _).trans (mul_le_mul hz (gauss_basis p A r).le
    (gauss_nonneg p A _) (mul_nonneg h.le (norm_nonneg _)))

include h h' ha in
theorem approx (hpow : ∀ x : D0 p A, gauss p A (x ^ p) = gauss p A x ^ p) (x : D0 p A) :
    ∃ y : D0 p A, gauss p A (y ^ p - x) ≤ ‖(p : A)‖ * gauss p A x := by
  let := normed p A h
  have := ultra p A h
  have he := approx_sum p (L := D0 p A) hpow ((gauss_p p A).trans_le h')
    ((powerBasis p A).repr x).support
    (fun r ↦ (powerBasis p A).repr x r • powerBasis p A r)
    (gauss_nonneg p A x)
    (fun r _ ↦ (gauss_mono p A _ r).trans_le (term_le p A x r)) (by
      intro r _
      obtain ⟨y, hy⟩ := approx_mono p A h ha ((powerBasis p A).repr x r) r
      refine ⟨y, hy.trans ?_⟩
      rw [norm_eq, gauss_p]
      exact mul_le_mul_of_nonneg_left ((gauss_mono p A _ r).trans_le (term_le p A x r)) h.le)
  rw [expand, norm_eq p A h (p : D0 p A), gauss_p] at he
  exact he

end ScottishThirtyThree.Roots
end
