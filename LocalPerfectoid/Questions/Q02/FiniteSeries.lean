module

public import LocalPerfectoid.Questions.Q02.GraphPolynomial

/-!
# Dense families of polynomials over a dense coefficient subring

A one-variable series has an ordinary natural-number index for each
coefficient. The subgroup of finite series with coefficients in W is dense
as soon as W is dense. We retain the actual coefficient bounds in the
finite expansion, including for the two-endpoint annulus norm.
-/

@[expose] public section
noncomputable section
namespace ScottishBook.Question02.Graph
open MvPowerSeries TauCeti.Huber Filter Topology

variable {R T : Type*} [NormedCommRing R] [NormedCommRing T]
  [IsUltrametricDist R] [IsUltrametricDist T]

def atTerm (x : Series R) (n : ℕ) : R := coeff (Finsupp.single 0 n) x.val

private theorem single_surj : Function.Surjective
    (Finsupp.single (0 : Fin 1) : ℕ → Fin 1 →₀ ℕ) := by
  intro d
  refine ⟨d 0, Finsupp.ext fun i ↦ ?_⟩
  rw [Subsingleton.elim i 0]
  simp

theorem ext_terms {x y : Series R} (h : ∀ n, atTerm x n = atTerm y n) : x = y := by
  apply Subtype.ext
  apply MvPowerSeries.ext
  intro d
  obtain ⟨n, rfl⟩ := single_surj d
  exact h n

theorem term_bound (x : Series R) (n : ℕ) : ‖atTerm x n‖ ≤ ‖x‖ :=
  norm_coeff_le_norm x _

theorem term_max (x : Series R) : ∃ n, ‖atTerm x n‖ = ‖x‖ := by
  obtain ⟨d, h⟩ := exists_norm_coeff_eq_norm x
  obtain ⟨n, rfl⟩ := single_surj d
  exact ⟨n, h⟩

theorem term_null (x : Series R) : Tendsto (atTerm x) atTop (𝓝 0) := by
  have h := isRestricted_iff_isRestricted_one.mpr x.property
  rw [isRestricted_iff_coeff] at h
  rw [← Nat.cofinite_eq_atTop]
  exact h.comp (Finsupp.single_injective 0).tendsto_cofinite

theorem const_val (a : R) : (const R a).val = C a := by
  change (restrictedMvPowerSeriesGaussEquiv (weightedC _ _ a) : Series R).val = _
  rw [coe_restrictedMvPowerSeriesGaussEquiv, coe_weightedC]

theorem indet_val (R : Type*) [NormedCommRing R] [IsUltrametricDist R] :
    (indet R).val = X 0 := by
  rw [indet, gauss, coe_restrictedMvPowerSeriesGaussEquiv, coe_weightedX]

theorem norm_const (a : R) : ‖const R a‖ = ‖a‖ := by
  rw [show const R a = (⟨C a, isRestricted_C _ a⟩ : Series R) from Subtype.ext (const_val a)]
  exact MvPowerSeries.norm_C _

theorem norm_indet [NormOneClass R] : ‖indet R‖ = 1 := by
  rw [show indet R = (⟨X 0, isRestricted_monomial _ (Finsupp.single 0 1) (1 : R)⟩ :
    Series R) from Subtype.ext (indet_val R)]
  exact MvPowerSeries.norm_X _

theorem term_sum (a : ℕ → R) (N n : ℕ) :
    atTerm (∑ j ∈ Finset.range N, const R (a j) * indet R ^ j) n =
      if n < N then a n else 0 := by
  simp only [atTerm, AddSubmonoidClass.coe_finsetSum, Subring.coe_mul,
    SubmonoidClass.coe_pow, const_val, indet_val, map_sum, coeff_C_mul, coeff_X_pow,
    (Finsupp.single_injective (0 : Fin 1)).eq_iff, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range]

theorem term_map {φ : R →+* T} (hc : Continuous φ) (x : Series R) (n : ℕ) :
    atTerm (onSeries hc x) n = φ (atTerm x n) := by
  obtain ⟨y, rfl⟩ := (gauss R).surjective x
  rw [onSeries_comm]
  simp only [atTerm, gauss, coe_restrictedMvPowerSeriesGaussEquiv, coeff_extend]

theorem term_graph_zero (v w : R) (x : Series R) :
    atTerm (gauss R (relation v w) * x) 0 = v * atTerm x 0 := by
  simp only [atTerm, Subring.coe_mul, gauss, relation_coe, sub_mul, mul_assoc,
    Finsupp.single_zero, map_sub, coeff_C_mul, coeff_zero_X_mul, mul_zero, sub_zero]

theorem term_graph_succ (v w : R) (x : Series R) (n : ℕ) :
    atTerm (gauss R (relation v w) * x) (n + 1) = v * atTerm x (n + 1) - w * atTerm x n := by
  rw [atTerm, Subring.coe_mul, gauss, relation_coe, sub_mul, mul_assoc,
    map_sub, coeff_C_mul, coeff_C_mul,
    show Finsupp.single (0 : Fin 1) (n + 1) = Finsupp.single 0 1 + Finsupp.single 0 n by
      rw [Nat.add_comm]; exact Finsupp.single_add _ _ _,
    MvPowerSeries.X, coeff_add_monomial_mul, one_mul]
  simp only [atTerm, Finsupp.single_add, add_comm]

/-- Polynomials with coefficients in the specified subring. -/
def finiteSeries (W : Subring R) : AddSubgroup (Series R) where
  carrier := {x | (∀ n, atTerm x n ∈ W) ∧ ∃ N, ∀ n ≥ N, atTerm x n = 0}
  zero_mem' := ⟨fun n ↦ by simp [atTerm], 0, fun n _ ↦ by simp [atTerm]⟩
  add_mem' := by
    rintro x y ⟨hx, N, hN⟩ ⟨hy, M, hM⟩
    have h (n) : atTerm (x + y) n = atTerm x n + atTerm y n := map_add _ _ _
    refine ⟨fun n ↦ h n ▸ W.add_mem (hx n) (hy n), max N M, fun n hn ↦ ?_⟩
    rw [h, hN n (by omega), hM n (by omega), zero_add]
  neg_mem' := by
    rintro x ⟨hx, N, hN⟩
    have h (n) : atTerm (-x) n = -atTerm x n := map_neg _ _
    refine ⟨fun n ↦ h n ▸ W.neg_mem (hx n), N, fun n hn ↦ ?_⟩
    rw [h, hN n hn, neg_zero]

theorem finite_expansion {W : Subring R} {x : Series R} (h : x ∈ finiteSeries W) :
    ∃ N, x = ∑ j ∈ Finset.range N, const R (atTerm x j) * indet R ^ j := by
  obtain ⟨-, N, hN⟩ := h
  refine ⟨N, ext_terms fun n ↦ ?_⟩
  rw [term_sum]
  split
  · rfl
  · exact hN n (by omega)

theorem finite_polynomial {W : Subring R} {x : Series R} (h : x ∈ finiteSeries W) :
    PolynomialPart R x := by
  obtain ⟨N, hN⟩ := finite_expansion h
  rw [hN]
  have H (j : ℕ) (a : R) : PolynomialPart R (const R a * indet R ^ j) := by
    induction j with
    | zero => rw [pow_zero, mul_one]; exact .constant a
    | succ j ih => rw [pow_succ, ← mul_assoc]; exact .shift ih
  clear hN
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    simpa using PolynomialPart.constant (R := R) 0
  | succ N ih =>
    rw [Finset.sum_range_succ]
    exact .add ih (H N _)

theorem dense_finiteSeries {W : Subring R} (h : Dense (W : Set R)) :
    Dense (finiteSeries W : Set (Series R)) := by
  intro x
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  choose a ha he using fun n ↦ Metric.mem_closure_iff.mp (h (atTerm x n)) ε hε
  obtain ⟨N, hN⟩ := (eventually_atTop.1 ((term_null x).eventually (Metric.ball_mem_nhds _ hε)))
  let z := ∑ j ∈ Finset.range N, const R (a j) * indet R ^ j
  have hz (n) : atTerm z n = if n < N then a n else 0 := term_sum a N n
  refine ⟨z, ⟨fun n ↦ ?_, N, fun n hn ↦ ?_⟩, ?_⟩
  · rw [hz]
    split
    · exact ha _
    · exact W.zero_mem
  · simp [hz, not_lt.mpr hn]
  · rw [dist_eq_norm]
    obtain ⟨n, hn⟩ := term_max (x - z)
    rw [← hn, show atTerm (x - z) n = atTerm x n - atTerm z n from map_sub _ _ _, hz]
    split
    · rw [← dist_eq_norm]; exact he n
    · rw [sub_zero]; exact mem_ball_zero_iff.mp (hN n (by omega))

end ScottishBook.Question02.Graph
end
end
