module
public import LocalPerfectoid.Questions.Q33.Laurent
public import LocalPerfectoid.Questions.Q33.Mixed

/-! # Power multiplicativity after the Laurent extension

Choose a maximizing exponent. In the sum of pure pth powers its coefficient
cannot be cancelled because multiplication of exponents by p is injective.
Mixed products have strictly smaller norm.
-/

@[expose] public section
noncomputable section
namespace ScottishThirtyThree.Laurent
open ScottishThirtyTwo.Laurent IsUltrametricDist UniformSpace

variable {A : Type} [NormedCommRing A] [IsUltrametricDist A] [NormOneClass A]

omit [IsUltrametricDist A] [NormOneClass A] in
theorem mono_pow (i : I) (a : A) (n : ℕ) :
    mono i a ^ n = mono (n • i) (a ^ n) :=
  AddMonoidAlgebra.single_pow i a n

omit [NormOneClass A] in
theorem norm_mono_pow (p : ℕ) (h : ∀ a : A, ‖a ^ p‖ = ‖a‖ ^ p) (i : I) (a : A) :
    ‖mono i a ^ p‖ = ‖mono i a‖ ^ p := by
  rw [mono_pow, norm_mono, norm_mono, h, mul_pow, Submodule.coe_smul_of_tower, Real.exp_nsmul]

omit [NormOneClass A] in
theorem term_bound (x : D A) (i : I) : ‖mono i (cf x i)‖ ≤ ‖x‖ :=
  (norm_mono i _).trans_le (term_le x i)

omit [NormOneClass A] in
theorem norm_nat_D (n : ℕ) : ‖(n : D A)‖ = ‖(n : A)‖ := by
  rw [← norm_embed (n : A), map_natCast]

omit [NormOneClass A] in
theorem norm_nat_B (n : ℕ) : ‖(n : B A)‖ = ‖(n : A)‖ := by
  rw [← norm_c (n : A), map_natCast]

variable (p : ℕ) [hp : Fact p.Prime] (h : ∀ a : A, ‖a ^ p‖ = ‖a‖ ^ p)
  (hpA : ‖(p : A)‖ < 1)

include h in
omit [NormOneClass A] in
private theorem pure_sum (x : D A) (hx : x ≠ 0) :
    ‖x‖ ^ p ≤ ‖∑ i ∈ (cf x).support, mono i (cf x i) ^ p‖ := by
  obtain ⟨i, hi⟩ := attains x
  change ‖x‖ = _ at hi
  have hn : i ∈ (cf x).support := by
    apply Finsupp.mem_support_iff.mpr
    intro h0
    rw [h0, norm_zero, zero_mul] at hi
    exact hx (norm_eq_zero.mp hi)
  let y := ∑ j ∈ (cf x).support, mono j (cf x j) ^ p
  have he : cf y (p • i) = cf x i ^ p := by
    change extract (p • i) y = _
    unfold y
    rw [map_sum, Finset.sum_eq_single_of_mem i hn]
    · change cf _ _ = _
      rw [mono_pow, cf_mono, ite_eq_left rfl]
    intro j _ hj
    change cf _ _ = _
    rw [mono_pow, cf_mono, ite_eq_right ((nsmul_right_inj hp.out.ne_zero).not.mpr hj)]
  have hb := term_bound y (p • i)
  rwa [he, ← mono_pow, norm_mono_pow p h, norm_mono, ← hi] at hb

include h hpA in
theorem prime_pow_D (x : D A) : ‖x ^ p‖ = ‖x‖ ^ p := by
  by_cases hx : x = 0
  · simp [hx, zero_pow hp.out.ne_zero]
  have herr := mixed_sum p (cf x).support (fun i ↦ mono i (cf x i)) (norm_nonneg x)
    (fun i _ ↦ term_bound x i)
  rw [expand, norm_nat_D] at herr
  have hlt := herr.trans_lt (mul_lt_of_lt_one_left (pow_pos (norm_pos_iff.mpr hx) _) hpA)
  have hl := pure_sum p h x hx
  refine (_root_.norm_pow_le _ _).antisymm (hl.trans_eq ?_)
  symm
  simpa only [norm_neg] using norm_eq_of_add_norm_lt_max
    (x := x ^ p) (y := -(∑ i ∈ (cf x).support, mono i (cf x i) ^ p))
    (by rw [norm_neg, ← sub_eq_add_neg]; exact hlt.trans_le (hl.trans (le_max_right _ _)))

include h hpA in
theorem prime_pow (x : B A) : ‖x ^ p‖ = ‖x‖ ^ p := by
  refine Completion.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro y
  have he : (↑(y ^ p) : B A) = (↑y : B A) ^ p := map_pow Completion.coeRingHom y p
  rw [← he, Completion.norm_coe, Completion.norm_coe, prime_pow_D p h hpA]

include h hpA in
theorem powMul : IsPowMul (‖·‖ : B A → ℝ) := by
  intro x n hnpos
  by_cases hx : x = 0
  · subst x
    simp [zero_pow (Nat.ne_of_gt hnpos)]
  have hi (k : ℕ) : ‖x ^ (p ^ k)‖ = ‖x‖ ^ (p ^ k) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_mul, pow_mul, prime_pow p h hpA, ih]
  have hn : n ≤ p ^ n := (Nat.lt_two_pow_self (n := n)).le.trans
    (Nat.pow_le_pow_left hp.out.two_le n)
  refine (_root_.norm_pow_le _ _).antisymm ?_
  apply le_of_mul_le_mul_right _ (pow_pos (norm_pos_iff.mpr hx) (p ^ n - n))
  rw [← pow_add, Nat.add_sub_of_le hn, ← hi]
  conv_lhs => rw [← Nat.add_sub_of_le hn, pow_add]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
    (_root_.norm_pow_le _ _) (norm_nonneg _))

end ScottishThirtyThree.Laurent
end
