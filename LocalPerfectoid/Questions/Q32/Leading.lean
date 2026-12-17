module

public import TauCeti.RingTheory.Perfectoid.Field
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Normed.Group.Ultra

/-! # The power-multiplicative norm on a weighted series algebra

Use contractive projections to the homogeneous terms. A product of
maximal terms has the leading degree only if each factor has the
leading degree. Ties between coefficient norms are allowed.
-/

@[expose] public section
noncomputable section
namespace ScottishThirtyTwo.Weighted
open Finset IsUltrametricDist

variable {I B : Type*} [AddCommMonoid I] [NormedCommRing B]

structure Grading (I B : Type*) [AddCommMonoid I] [NormedCommRing B] where
  part : I → Set B
  one : (1 : B) ∈ part 0
  mul : ∀ {i j : I} {x y : B}, x ∈ part i → y ∈ part j → x * y ∈ part (i + j)
  proj : I → B →+ B
  bound : ∀ i x, ‖proj i x‖ ≤ ‖x‖
  same : ∀ {i : I} {x : B}, x ∈ part i → proj i x = x
  other : ∀ {i j : I} {x : B}, x ∈ part i → i ≠ j → proj j x = 0
  power : ∀ {i : I} {x : B}, x ∈ part i → ∀ n : ℕ, 0 < n → ‖x ^ n‖ = ‖x‖ ^ n

variable (G : Grading I B)

theorem Grading.prod_mem {J : Type*} (s : Finset J) (d : J → I) (x : J → B)
    (h : ∀ i, x i ∈ G.part (d i)) : ∏ i ∈ s, x i ∈ G.part (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using G.one
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi]
    exact G.mul (h i) ih

variable [NormOneClass B] [IsUltrametricDist B]
  [LinearOrder I] [IsOrderedCancelAddMonoid I]

omit [NormOneClass B] in
private theorem sum_lt_bound {J : Type*} (s : Finset J) (x : J → B) {r : ℝ}
    (hr : 0 < r) (h : ∀ i ∈ s, ‖x i‖ < r) : ‖∑ i ∈ s, x i‖ < r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (norm_add_le_max _ _).trans_lt (max_lt (h _ (mem_insert_self _ _))
      (ih fun j hj ↦ h _ (mem_insert_of_mem hj)))

omit [IsUltrametricDist B] in
private theorem prod_lt_bound {n : ℕ} (x : Fin n → B) {r : ℝ}
    (hr : 0 < r) (h : ∀ i, ‖x i‖ ≤ r) (j : Fin n) (hj : ‖x j‖ < r) :
    ‖∏ i, x i‖ < r ^ n := by
  have hb : ∏ i ∈ univ.erase j, ‖x i‖ ≤ ∏ _i ∈ univ.erase j, r :=
    prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ h i)
  refine (Finset.norm_prod_le _ _).trans_lt ?_
  have e : r ^ n = ∏ _i : Fin n, r := by simp
  rw [e, ← mul_prod_erase _ _ (mem_univ j), ← mul_prod_erase _ (fun _ ↦ r) (mem_univ j)]
  exact (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans_lt
    (mul_lt_mul_of_pos_right hj (prod_pos (fun _ _ ↦ hr)))

theorem Grading.pow_finset (s : Finset I) (x : I → B) (hx : ∀ i, x i ∈ G.part i)
    (n : ℕ) (hn : 0 < n) : ‖(∑ i ∈ s, x i) ^ n‖ = ‖∑ i ∈ s, x i‖ ^ n := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [zero_pow hn.ne']
  obtain ⟨b, hb, hm⟩ := s.exists_max_image (fun i ↦ ‖x i‖) hs
  let r := ‖x b‖
  have hu : ‖∑ i ∈ s, x i‖ ≤ r := norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) hm
  apply (norm_pow_le' _ hn).antisymm
  refine (pow_le_pow_left₀ (norm_nonneg _) hu n).trans ?_
  by_cases hr : r = 0
  · rw [hr, zero_pow hn.ne']
    exact norm_nonneg _
  have hr' : 0 < r := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hr)
  let S := s.filter fun i ↦ ‖x i‖ = r
  have hS : S.Nonempty := ⟨b, mem_filter.mpr ⟨hb, rfl⟩⟩
  let a : s := ⟨S.max' hS, (mem_filter.mp (S.max'_mem hS)).1⟩
  have ha : ‖x a.val‖ = r := (mem_filter.mp (S.max'_mem hS)).2
  let v : Fin n → s := fun _ ↦ a
  let d (w : Fin n → s) := ∑ j, (w j).val
  let z (w : Fin n → s) := ∏ j, x (w j).val
  have hz (w) : z w ∈ G.part (d w) :=
    G.prod_mem univ _ _ (fun j ↦ hx (w j).val)
  let P := G.proj (d v)
  have H (w : Fin n → s) (hw : w ≠ v) : ‖P (z w)‖ < r ^ n := by
    by_cases he : d w = d v
    · have hle (j : Fin n) : ‖x (w j).val‖ ≤ r := hm _ (w j).property
      by_cases h : ∃ j, ‖x (w j).val‖ < r
      · obtain ⟨j, hj⟩ := h
        exact (G.bound _ _).trans_lt (prod_lt_bound (fun k ↦ x (w k).val) hr' hle j hj)
      have htop (j) : (w j).val ≤ a.val :=
        S.le_max' _ (mem_filter.mpr ⟨(w j).property, (hle j).eq_or_lt.resolve_right
          (fun h' ↦ h ⟨j, h'⟩)⟩)
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hw
      exact False.elim ((ne_of_lt (sum_lt_sum (s := univ) (f := fun i ↦ (w i).val)
        (g := fun i ↦ (v i).val) (fun i _ ↦ htop i)
        ⟨j, mem_univ _, lt_of_le_of_ne (htop j) (fun h' ↦ hj (Subtype.ext h'))⟩)) he)
    · change ‖G.proj _ _‖ < _
      rw [G.other (hz w) he, norm_zero]
      exact pow_pos hr' _
  have hv : ‖P (z v)‖ = r ^ n := by
    have h : P (z v) = z v := G.same (hz v)
    rw [h, show z v = x a.val ^ n by simp [z, v], G.power (hx _) _ hn, ha]
  have ht := sum_lt_bound (univ.erase v) (fun w ↦ P (z w)) (pow_pos hr' n)
    (fun w hw ↦ H w (mem_erase.mp hw).1)
  have he : (∑ i ∈ s, x i) ^ n = ∑ w, z w := by
    rw [sum_subtype s (fun _ ↦ Iff.rfl) x, Fintype.sum_pow]
  rw [he]
  refine le_trans ?_ (G.bound (d v) _)
  change r ^ n ≤ ‖P _‖
  rw [map_sum, ← add_sum_erase _ _ (mem_univ v)]
  by_contra! h
  have h' := (norm_add_le_max _ _).trans_lt
    (max_lt h (show ‖ - (∑ w ∈ univ.erase v, P (z w))‖ < r ^ n by
    rwa [norm_neg]))
  rw [add_neg_cancel_right, hv] at h'
  exact lt_irrefl _ h'

/-- Passing to arbitrary convergent expansions uses continuity of powers. -/
theorem Grading.isPowMul (he : ∀ x : B, ∃ a : I → B,
    (∀ i, a i ∈ G.part i) ∧ HasSum a x) : IsPowMul (‖·‖ : B → ℝ) := by
  intro x n hn
  obtain ⟨a, ha, hs⟩ := he x
  have cl : IsClosed {x : B | ‖x ^ n‖ = ‖x‖ ^ n} :=
    isClosed_eq (continuous_id.pow n).norm (continuous_id.norm.pow n)
  exact cl.mem_of_tendsto hs (Filter.Eventually.of_forall fun s ↦ G.pow_finset s a ha n hn)

omit [NormOneClass B] [IsUltrametricDist B] [LinearOrder I] [IsOrderedCancelAddMonoid I] in
/-- The component bound for an expansion follows from bounded projections. -/
theorem Grading.term_le {x : B} {a : I → B} (ha : ∀ i, a i ∈ G.part i)
    (hs : HasSum a x) (i : I) : ‖a i‖ ≤ ‖x‖ := by
  classical
  have hl : LipschitzWith 1 (G.proj i) := by
    apply LipschitzWith.of_dist_le_mul
    intro y z
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, NNReal.coe_one, one_mul]
    exact G.bound _ _
  have ht : Filter.Tendsto (fun s : Finset I ↦ G.proj i (∑ j ∈ s, a j))
      Filter.atTop (nhds (a i)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [Filter.eventually_ge_atTop ({i} : Finset I)] with s h
    rw [map_sum, Finset.sum_eq_single_of_mem i (Finset.singleton_subset_iff.mp h)
      (fun j _ hj ↦ G.other (ha j) hj), G.same (ha i)]
  have h : G.proj i x = a i :=
    tendsto_nhds_unique ((hl.continuous.tendsto x).comp hs) ht
  exact h ▸ G.bound i x

end ScottishThirtyTwo.Weighted
end
