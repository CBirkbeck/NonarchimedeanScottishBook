module

public import LocalPerfectoid.Questions.Q33.WittSlots
public import LocalPerfectoid.Questions.Q33.Mixed

/-!
# Separation under Frobenius

The mixed terms carry an extra factor of `p`, so their norms are strictly
below the largest weight as soon as the family is nonzero. Every single
digit power occupies a different position. This proves a max formula,
including the norm identity for `p`th powers.
-/

@[expose] public section
noncomputable section

namespace ScottishThirtyThree.Witt
open WittVector Finset

variable (p : ℕ) [hp : Fact p.Prime] {S : Type*} [CommRing S] [CharP S p] [PerfectRing S p]
  (x : S)

local notation "W" => WittVector p S

/-- Evaluate the weighted `p`th powers after truncation. -/
def partialSum (a : Fin p → W) (N : ℕ) : W :=
  ∑ i, (p : W) ^ i.val * (∑ n ≤ N, atom p (a i) n) ^ p

theorem partialSum_dvd (a : Fin p → W) (N : ℕ) :
    (p : W) ^ (N + 1) ∣ (∑ i, (p : W) ^ i.val * (a i) ^ p) - partialSum p a N := by
  rw [partialSum, ← sum_sub_distrib]
  refine dvd_sum fun i _ ↦ ?_
  rw [← mul_sub]
  exact dvd_mul_of_dvd_right
    ((pow_dvd_sub_sum_teichmullerCoeff (a i) N).trans (sub_dvd_pow_sub_pow _ _ p)) _

theorem norm_p_le : norm p x (p : W) ≤ Real.exp (-1) := by
  simpa only [one_mul, pow_one, Nat.cast_one] using
    (shift p x (1 : W) 1).le.trans
      (mul_le_of_le_one_left (Real.exp_pos _).le (le_one p x _))

variable [IsHausdorff (Ideal.span {x}) S]

theorem one [Nontrivial S] : norm p x (1 : W) = 1 := by
  have h0 : 0 < norm p x (1 : W) := (nonneg p x _).lt_of_ne fun h ↦
    one_ne_zero (eq_zero p x h.symm)
  apply (le_one p x _).antisymm
  apply le_of_mul_le_mul_left _ h0
  simpa only [one_mul, mul_one] using mul p x (1 : W) 1

theorem prime [Nontrivial S] :
    letI := normed p x
    ‖(p : W)‖ = Real.exp (-1) := by
  change norm p x (p : W) = _
  simpa only [one p x, one_mul, pow_one, Nat.cast_one] using shift p x (1 : W) 1

theorem error (a : Fin p → W) (N : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i : Fin p, Real.exp (-(i.val : ℝ)) * norm p x (a i) ^ p ≤ r) :
    norm p x (partialSum p a N - slots p a N) ≤ Real.exp (-1) * r := by
  let _ := normed p x
  have _ := ultra p x
  rw [partialSum, slots, ← sum_sub_distrib]
  refine sum p x _ _ (mul_nonneg (Real.exp_pos _).le hr) fun i _ ↦ ?_
  rw [← mul_sub, mul_comm, shift]
  have hmix := mixed_sum p (Iic N) (atom p (a i)) (nonneg p x (a i))
    (fun j _ ↦ (atom_norm p x (a i) j).le.trans (term_le p x _ _))
  apply (mul_le_mul_of_nonneg_right hmix (Real.exp_pos _).le).trans
  rw [mul_assoc, mul_comm _ (Real.exp _)]
  exact mul_le_mul (norm_p_le p x) (h i)
    (mul_nonneg (Real.exp_pos _).le (pow_nonneg (nonneg p x _) _)) (Real.exp_pos _).le

private theorem absorb (a : Fin p → W) (i : Fin p) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ j : Fin p, Real.exp (-(j.val : ℝ)) * norm p x (a j) ^ p ≤ r) :
    Real.exp (-(i.val : ℝ)) * norm p x (a i) ^ p ≤
      max (norm p x (∑ j, (p : W) ^ j.val * (a j) ^ p)) (Real.exp (-1) * r) := by
  let M := max (norm p x (∑ j, (p : W) ^ j.val * (a j) ^ p)) (Real.exp (-1) * r)
  let b := ∑ j, (p : W) ^ j.val * (a j) ^ p
  have hs : BddAbove (Set.range (term p x (a i))) := ⟨1, by
    rintro _ ⟨j, rfl⟩; exact term_le_one p x _ _⟩
  refine closure_minimal (s := Set.range (term p x (a i))) ?_
    (isClosed_le (f := fun t : ℝ ↦ Real.exp (-(i.val : ℝ)) * t ^ p)
      (g := fun _ ↦ M) (by fun_prop) continuous_const)
    (csSup_mem_closure (Set.range_nonempty _) hs)
  rintro _ ⟨n, rfl⟩
  let N := i.val + n * p
  have hn : n ≤ N := (Nat.le_mul_of_pos_right n hp.out.pos).trans (Nat.le_add_left _ _)
  change Real.exp (-(i.val : ℝ)) * term p x (a i) n ^ p ≤ M
  rw [← slots_term p x a N i n hn]
  let e := partialSum p a N - slots p a N
  have he : (p : W) ^ (N + 1) ∣ b - e - slots p a N := by
    rw [show b - e - slots p a N = b - partialSum p a N by dsimp [e]; abel]
    exact partialSum_dvd p a N
  change term p x (slots p a N) N ≤ M
  rw [term, ← pow_dvd_sub_iff_forall_teichmullerCoeff_eq.mp he N le_rfl]
  apply (term_le p x _ _).trans
  rw [sub_eq_add_neg]
  apply (add p x b (-e)).trans
  rw [neg]
  exact max_le_max le_rfl (error p x a N hr h)

/-- The `p`th powers separate, with exact lower bounds for every residue class. -/
theorem slots_le (a : Fin p → W) (i : Fin p) :
    Real.exp (-(i.val : ℝ)) * norm p x (a i) ^ p ≤
      norm p x (∑ j, (p : W) ^ j.val * (a j) ^ p) := by
  let w := fun i : Fin p ↦ Real.exp (-(i.val : ℝ)) * norm p x (a i) ^ p
  obtain ⟨k, _, hk⟩ := exists_max_image univ w ⟨i, mem_univ i⟩
  refine (hk i (mem_univ i)).trans ?_
  have hn : 0 ≤ w k := mul_nonneg (Real.exp_pos _).le (pow_nonneg (nonneg p x _) _)
  by_contra! h
  have hl : 0 < w k := (nonneg p x _).trans_lt h
  have hu := absorb p x a k hn (fun j ↦ hk j (mem_univ j))
  exact hu.not_gt (max_lt h (mul_lt_of_lt_one_left hl
    (Real.exp_lt_one_iff.mpr (by norm_num))))

theorem sep (a : Fin p → W) (i : Fin p) :
    letI := normed p x
    ‖(p : W)‖ ^ i.val * ‖a i‖ ^ p ≤ ‖∑ j, (p : W) ^ j.val * (a j) ^ p‖ := by
  refine le_trans ?_ (slots_le p x a i)
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (nonneg p x _) _)
  apply (pow_le_pow_left₀ (nonneg p x (p : W)) (norm_p_le p x) i.val).trans
  rw [← Real.exp_natCast_mul, mul_neg_one]

theorem prime_pow (a : W) : norm p x (a ^ p) = norm p x a ^ p := by
  let _ := normed p x
  refine le_antisymm (norm_pow_le' a hp.out.pos) ?_
  let k : Fin p := ⟨0, hp.out.pos⟩
  let f := fun i ↦ if i = k then a else 0
  have h := slots_le p x f k
  rw [sum_eq_single k] at h
  · simpa [f, k] using h
  · intro i _ hi
    simp [f, hi, zero_pow hp.out.ne_zero]
  · simp

end ScottishThirtyThree.Witt
end
