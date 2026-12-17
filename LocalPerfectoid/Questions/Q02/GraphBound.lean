module

public import TauCeti.RingTheory.Huber.Restricted.Gauss.Norm
public import TauCeti.RingTheory.Huber.LocalizationTopology.Quotient
import Mathlib.Tactic.Ring

/-!
# Closed graph ideals without a noetherian hypothesis

Multiplication by b - X or 1 - b X on R⟨X⟩ is bounded below by 1 for
a power-multiplicative ultrametric norm. In fact only ‖a²‖ = ‖a‖² is
used. If the product had smaller norm, a coefficient of maximal norm
would force another coefficient of maximal norm one place farther in
a fixed direction. At one end this contradicts restrictedness, at the
other the constant coefficient equation.
-/

@[expose] public section
noncomputable section
namespace ScottishBook.Question02.Graph

open Filter Topology IsUltrametricDist MvPowerSeries TauCeti.Huber

variable {R : Type*} [NormedCommRing R] [IsUltrametricDist R]

/-- At a maximum, a near cancellation by b times a neighbour forces
that neighbour to attain the maximum too. -/
private theorem propagate (hsq : ∀ a : R, ‖a ^ 2‖ = ‖a‖ ^ 2)
    {a b c : R} {r : ℝ} (ha : ‖a‖ = r) (hc : ‖c‖ ≤ r) (hb : ‖b * a‖ ≤ r)
    (he : ‖a - b * c‖ < r) : ‖c‖ = r := by
  have hr := (norm_nonneg _).trans_lt he
  apply le_antisymm hc
  by_contra! h
  have H : ‖a ^ 2‖ < r * r := by
    rw [show a ^ 2 = a * (a - b * c) + (b * a) * c by ring]
    apply (norm_add_le_max _ _).trans_lt
    apply max_lt
    · apply (norm_mul_le _ _).trans_lt
      rw [ha]
      exact mul_lt_mul_of_pos_left he hr
    · apply (norm_mul_le _ _).trans_lt
      exact (mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans_lt
        (mul_lt_mul_of_pos_left h hr)
  rw [hsq, ha, sq] at H
  exact lt_irrefl _ H

private theorem control {x y : R} {r : ℝ} (h : ‖x - y‖ < r) (hy : ‖y‖ ≤ r) :
    ‖x‖ ≤ r := by
  simpa only [sub_add_cancel] using
    (norm_add_le_max (x - y) y).trans (max_le h.le hy)

/-- Both recurrences in one statement, valid also in the zero ring. -/
theorem coefficient_bound (hsq : ∀ a : R, ‖a ^ 2‖ = ‖a‖ ^ 2)
    (a : ℕ → R) (ha : Tendsto a atTop (𝓝 0)) {r : ℝ}
    (hle : ∀ n, ‖a n‖ ≤ r) (hmax : ∃ n, ‖a n‖ = r)
    (t s : R) (h : t = 1 ∨ s = 1) {e : ℝ}
    (hzero : ‖t * a 0‖ ≤ e) (hstep : ∀ n, ‖t * a (n + 1) - s * a n‖ ≤ e) :
    r ≤ e := by
  by_contra! he
  obtain ⟨n, hn⟩ := hmax
  have hr := (norm_nonneg _).trans_lt (hzero.trans_lt he)
  rcases h with rfl | rfl
  · simp only [one_mul] at hstep hzero
    have H (k : ℕ) : ‖a k‖ ≠ r := by
      induction k with
      | zero => exact (hzero.trans_lt he).ne
      | succ k ih =>
        intro hk
        have hb := control (x := s * a (k + 1))
          (by rw [norm_sub_rev]; exact (hstep (k + 1)).trans_lt he) (hle (k + 2))
        exact ih (propagate hsq hk (hle k) hb ((hstep k).trans_lt he))
    exact H n hn
  · simp only [one_mul] at hstep
    have hb (k : ℕ) : ‖t * a k‖ ≤ r := by
      cases k with
      | zero => exact hzero.trans he.le
      | succ k => exact control ((hstep k).trans_lt he) (hle k)
    have H (k : ℕ) (hk : n ≤ k) : ‖a k‖ = r := by
      induction k, hk using Nat.le_induction with
      | base => exact hn
      | succ k _ ih =>
        exact propagate hsq ih (hle (k + 1)) (hb k)
          (by rw [norm_sub_rev]; exact (hstep k).trans_lt he)
    obtain ⟨k, hk, hk'⟩ := ((eventually_ge_atTop n).and
      (ha.eventually (Metric.ball_mem_nhds _ hr))).exists
    exact (H k hk).not_lt (mem_ball_zero_iff.mp hk')

/-- The unit-radius restricted series used to compute the rational ring. -/
abbrev Series (R : Type*) [NormedCommRing R] [IsUltrametricDist R] :=
  MvPowerSeries.IsRestricted.subring (R := R) (fun _ : Fin 1 ↦ 1)

private def idx (n : ℕ) : Fin 1 →₀ ℕ := Finsupp.single 0 n

private theorem idx_surj : Function.Surjective idx := by
  intro d
  refine ⟨d 0, ?_⟩
  apply Finsupp.ext
  intro i
  rw [Subsingleton.elim i 0]
  simp [idx]

private theorem vanish (a : Series R) :
    Tendsto (fun n ↦ coeff (idx n) a.val) atTop (𝓝 0) := by
  have h := (isRestricted_iff_isRestricted_one.mpr a.property)
  rw [isRestricted_iff_coeff] at h
  have h' : Function.Injective idx := Finsupp.single_injective 0
  rw [← Nat.cofinite_eq_atTop]
  exact h.comp h'.tendsto_cofinite

/-- A norm bound in Tau Ceti's Gauss model of the restricted series. -/
theorem graph_bound (hsq : ∀ a : R, ‖a ^ 2‖ = ‖a‖ ^ 2)
    (t s : R) (h : t = 1 ∨ s = 1) (b : Series R)
    (hb : b.val = C t - C s * X 0) (a : Series R) :
    ‖a‖ ≤ ‖b * a‖ := by
  let v := fun n ↦ coeff (idx n) a.val
  have hmax : ∃ n, ‖v n‖ = ‖a‖ := by
    obtain ⟨d, hd⟩ := exists_norm_coeff_eq_norm a
    obtain ⟨n, rfl⟩ := idx_surj d
    exact ⟨n, hd⟩
  apply coefficient_bound hsq v (vanish a) (fun n ↦ norm_coeff_le_norm a _) hmax t s h
  · have H := norm_coeff_le_norm (b * a) 0
    change ‖coeff 0 (b.val * a.val)‖ ≤ _ at H
    rw [hb, sub_mul, mul_assoc, map_sub, coeff_C_mul, coeff_C_mul,
      coeff_zero_X_mul, mul_zero, sub_zero] at H
    simpa [v, idx] using H
  · intro n
    have H := norm_coeff_le_norm (b * a) (idx (n + 1))
    change ‖coeff (idx (n + 1)) (b.val * a.val)‖ ≤ _ at H
    rw [hb, sub_mul, mul_assoc, map_sub, coeff_C_mul, coeff_C_mul,
      show idx (n + 1) = Finsupp.single 0 1 + idx n by
        rw [Nat.add_comm]; exact Finsupp.single_add _ _ _,
      MvPowerSeries.X, coeff_add_monomial_mul, one_mul] at H
    simpa only [v, idx, Finsupp.single_add, add_comm] using H

/-- Multiplication by either graph equation is a closed embedding. -/
theorem graph_antilipschitz (hsq : ∀ a : R, ‖a ^ 2‖ = ‖a‖ ^ 2)
    (t s : R) (h : t = 1 ∨ s = 1) (b : Series R)
    (hb : b.val = C t - C s * X 0) :
    AntilipschitzWith 1 (fun a : Series R ↦ b * a) := by
  apply AntilipschitzWith.of_le_mul_dist
  intro x y
  simp only [NNReal.coe_one, one_mul, dist_eq_norm, ← mul_sub]
  exact graph_bound hsq t s h b hb _

abbrev Restricted (R : Type*) [NormedCommRing R] [IsUltrametricDist R] :=
  weightedRestrictedSubring (fun _ : Fin 1 ↦ ({1} : Set R)) isWeightFamily_one_weight

def relation (t s : R) : Restricted R :=
  weightedC _ isWeightFamily_one_weight t -
    weightedC _ isWeightFamily_one_weight s * weightedX _ isWeightFamily_one_weight 0

theorem relation_coe (t s : R) :
    (restrictedMvPowerSeriesGaussEquiv (relation t s)).val = C t - C s * X 0 := by
  rw [coe_restrictedMvPowerSeriesGaussEquiv]
  simp only [relation, AddSubgroupClass.coe_sub, Subring.coe_mul, coe_weightedX, coe_weightedC]

theorem relation_injective (hsq : ∀ a : R, ‖a ^ 2‖ = ‖a‖ ^ 2)
    (t s : R) (h : t = 1 ∨ s = 1) :
    Function.Injective (fun a : Restricted R ↦ relation t s * a) := by
  intro x y he
  have he' := congrArg restrictedMvPowerSeriesGaussEquiv he
  simp only [map_mul] at he'
  exact restrictedMvPowerSeriesGaussEquiv.injective
    ((graph_antilipschitz hsq t s h _ (relation_coe t s)).injective he')

theorem relation_ideal (t s : R) :
    rationalRelationIdeal (fun _ : Fin 1 ↦ t) s = Ideal.span {relation t s} := by
  rw [rationalRelationIdeal_def]
  congr 1
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    rw [Subsingleton.elim i 0]
    exact Set.mem_singleton _
  · rintro rfl
    exact ⟨0, rfl⟩

/-- The closedness input to rationalQuotientRingEquiv for both Laurent
directions. There is no reducedness assumption on further localisations. -/
theorem closed_relation [CompleteSpace R] (hsq : ∀ a : R, ‖a ^ 2‖ = ‖a‖ ^ 2)
    (t s : R) (h : t = 1 ∨ s = 1) :
    IsClosed (rationalRelationIdeal (fun _ : Fin 1 ↦ t) s : Set (Restricted R)) := by
  let e : Restricted R ≃+* Series R := restrictedMvPowerSeriesGaussEquiv
  have H := graph_antilipschitz hsq t s h _ (relation_coe t s)
  have hc : IsClosed (Set.range (fun a : Series R ↦ e (relation t s) * a)) :=
    H.isClosed_range (uniformContinuous_of_continuousAt_zero (AddMonoidHom.mulLeft _)
      (continuous_const.mul continuous_id).continuousAt)
  have he : (rationalRelationIdeal (fun _ : Fin 1 ↦ t) s : Set (Restricted R)) =
      e ⁻¹' Set.range (fun a : Series R ↦ e (relation t s) * a) := by
    rw [relation_ideal]
    ext x
    rw [SetLike.mem_coe, Ideal.mem_span_singleton, Set.mem_preimage, Set.mem_range]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨e y, (map_mul e _ _).symm⟩
    · rintro ⟨y, hy⟩
      refine ⟨e.symm y, e.injective ?_⟩
      rw [map_mul, e.apply_symm_apply]
      exact hy.symm
  rw [he]
  exact hc.preimage continuous_restrictedMvPowerSeriesGaussEquiv

end ScottishBook.Question02.Graph
end
end
