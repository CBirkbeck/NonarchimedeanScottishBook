module

public import LocalPerfectoid.Questions.Q30.PairChart

/-!
# The quantitative lifting estimate in the deformed charts

Each lift has norm at most a fixed multiple of the norm of the
original Laurent term at the cut. Its constant term has a strictly
contractive error. No free root occurs in any of its coefficients.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty.Deformation.Range.PairedLift
open Annulus Annulus.Paired Correction Radii Disc

variable {F : Type} [Field F] {l r u t : ℝ}
    (S : Shifts t) (f : ℕ → Word) (m : ℤ)

theorem part_bound (i : ℕ)
    (hi : if 0 ≤ m then a ≤ u ∧ u ≤ t else t ≤ u ∧ u ≤ b) :
    ‖part S f m F u u i‖ ≤ Real.exp (S.cost i) := by
  have he := wordPair_bound (X := evenVars (F := F) u u i) (fun _ ↦ const_le _) gauss
    (a_lt_s i).le (s_lt_b i).le (decide (0 ≤ m))
    (by simpa only [decide_eq_true_eq] using hi) (S.H i) (S.N i) (f i)
    (fun h ↦ (S.lower i h).1) (fun h ↦ (S.upper i h).1)
  rw [Prod.norm_def, max_le_iff] at he ⊢
  have hp : ‖(power (unit (1, 0)) (unit (0, 1)) 1 0 : Fibre F u)‖ ≤ 1 :=
    (gauss 1 0).trans (Real.exp_le_one_iff.mpr (by simp))
  exact ⟨he.1, (norm_mul_le_of_le hp he.2).trans (one_mul _).le⟩

theorem linear_bound (i : ℕ) (hl : l ≤ r)
    (hi : ∀ u, l ≤ u → u ≤ r → if 0 ≤ m then a ≤ u ∧ u ≤ t else t ≤ u ∧ u ≤ b) :
    ‖linear S f m F l r i‖ ≤ Real.exp (S.cost i) := by
  have he (u : ℝ) (h : l ≤ u) (k : u ≤ r) :
      ‖ev h k (part S f m F l r i).1‖ ≤ Real.exp (S.cost i) ∧
      ‖ev h k (part S f m F l r i).2‖ ≤ Real.exp (S.cost i) := by
    have hh := part_bound (F := F) S f m i (hi u h k)
    unfold part at hh
    rw [← ev_pair S f m h k, Prod.norm_def, max_le_iff] at hh
    exact hh
  have ha : ‖part S f m F l r i‖ ≤ Real.exp (S.cost i) := by
    rw [Prod.norm_def, max_le_iff, endpoints hl, endpoints hl]
    exact ⟨max_le (he _ le_rfl hl).1 (he _ hl le_rfl).1,
      max_le (he _ le_rfl hl).2 (he _ hl le_rfl).2⟩
  rw [Prod.norm_def, max_le_iff] at ha
  unfold linear
  apply (IsUltrametricDist.norm_add_le_max _ _).trans
  simp only [norm_C]
  refine max_le ha.1 ((norm_mul_le _ _).trans ?_)
  rw [norm_C, norm_X, norm_one, mul_one]
  exact (norm_mul_le_of_le (show ‖coord (F := F) l r i‖ ≤ 1 from const_le _) ha.2).trans
    (one_mul _).le

theorem packet_bound (z : Residue F) (E : Finset ℕ) (d : ℤ) (hl : l ≤ r)
    (hi : ∀ u, l ≤ u → u ≤ r → if 0 ≤ m then a ≤ u ∧ u ≤ t else t ≤ u ∧ u ≤ b) :
    ‖packet S f m z E d l r‖ ≤ S.bound * Real.exp (t * m - d) := by
  have ha : ‖(C (term (d, m) z) : Raw F l r)‖ ≤ Real.exp (t * m - d) := by
    rw [norm_C]
    rw [endpoints hl]
    have hw (u : ℝ) (h : l ≤ u) (k : u ≤ r) :
        ‖ev h k (term (d, m) z)‖ ≤ Real.exp (t * m - d) := by
      have hs := hi u h k
      rw [ev_term, term_const, ← power_eq]
      refine ((norm_mul_le_of_le (gauss d m) (const_le z)).trans (mul_one _).le).trans
        (Real.exp_le_exp.mpr (sub_le_sub ?_ le_rfl))
      split at hs
      · rename_i h'
        exact mul_le_mul_of_nonneg_right hs.2 (by exact_mod_cast h')
      · rename_i h'
        exact mul_le_mul_of_nonpos_right hs.1 (by exact_mod_cast le_of_not_ge h')
    exact max_le (hw _ le_rfl hl) (hw _ hl le_rfl)
  rw [mul_comm S.bound]
  exact norm_mul_le_of_le ha (prod_bound S.cost S.cost_nonneg S.finite E _
    (fun i _ ↦ linear_bound S f m i hl hi))

theorem packet_empty (z : Residue F) (E : Finset ℕ) (d : ℤ) :
    entry 0 (packet S f m z E d l r) = corrected S z E f d m l r ∅ := by
  have hp : entry 0 (∏ i ∈ E, linear S f m F l r i) =
      ∏ i ∈ E, (part S f m F l r i).1 := by
    induction E using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, Finset.prod_empty, ← map_one (C (R := SectionRing F l r)),
        entry_C, ite_eq_left rfl]
    | insert i E h ih =>
      rw [Finset.prod_insert h, Finset.prod_insert h, entry_zero_mul, ih]
      simp [linear]
  rw [packet, entry_C_mul, hp, term_const, ← power_eq]
  simp only [corrected, Shifts.entry, mixed, Finset.empty_subset, ↓reduceIte, Finset.notMem_empty]

theorem packet_error (z : Residue F) (E : Finset ℕ) (d : ℤ) (hl : l ≤ t) (hr : t ≤ r) :
    ‖raw (t := t) z E f d m - atRadius hl hr (packet S f m z E d l r) 0‖ ≤
      S.error * Real.exp (t * m - d) := by
  rw [atRadius, packet_empty]
  exact error S z E f d m hl hr

/-- No derivative in a free root can occur, even in positive disc degree. -/
theorem packet_free (z : Residue F) (hz : Passive z) (E : Finset ℕ) (d : ℤ)
    (hl : l ≤ u) (hr : u ≤ r) (i : ℕ) (hs : s i < t) (n : ℕ) :
    rootOp u i (atRadius hl hr (packet S f m z E d l r) n) = 0 := by
  have h (x y : Raw F l r)
      (hx : ∀ n, rootOp u i (atRadius hl hr x n) = 0)
      (hy : ∀ n, rootOp u i (atRadius hl hr y n) = 0) (n : ℕ) :
      rootOp u i (atRadius hl hr (x * y) n) = 0 := by
    rw [atRadius_mul, map_sum]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [rootOp_rule, hx, hy, mul_zero, mul_zero, add_zero]
  unfold packet
  apply h
  · intro n
    rw [atRadius, entry_C]
    split
    · rw [ev_term, term_const, rootOp_rule, rootOp_const, hz.1, rootOp_mono,
        mul_zero, mul_zero, add_zero]
    simp
  induction E using Finset.induction_on with
  | empty =>
    intro k
    rw [Finset.prod_empty, ← map_one (C (R := SectionRing F l r)), atRadius, entry_C]
    split
    · simpa only [term_one, map_one] using (rootOp_mono (F := F) u i 0)
    simp
  | insert j E hj ih =>
    rw [Finset.prod_insert hj]
    refine h _ _ ?_ ih
    intro k
    match k with
    | 0 => rw [at_zero, (part_root S f m u j i).1]
    | 1 =>
      rw [linear_root]
      split
      · rename_i he
        subst j
        simp [part, Shifts.pair, wordPair, hs]
      · rfl
    | k + 2 => rw [at_more, map_zero]

end ScottishThirty.Deformation.Range.PairedLift
end
