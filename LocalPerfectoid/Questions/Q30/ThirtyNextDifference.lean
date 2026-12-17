module

public import LocalPerfectoid.Questions.Q30.ThirtyNext
public import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Tactic.Ring

/-!
# One-step approximation at a rational cut

For the proposed example in Problem 30 the overlap admits a finite list of
free infinitesimal monomials. The coefficient replacements in the ordinary
construction need only approximate a scalar monomial once. Density handles
each of the finite free monomials and completeness corrects the residual.
-/

@[expose] public section
namespace ScottishThirty.Patching
open Filter Topology Function

section Iteration
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] [CompleteSpace E]

/-- Uniformly bounded lifts with a relative error below one suffice. -/
theorem onto_of_approx (L : E →+ F) (hL : Continuous L)
    {M c : ℝ} (hM : 0 ≤ M) (hc : 0 ≤ c) (hc' : c < 1)
    (step : ∀ y, ∃ x, ‖x‖ ≤ M * ‖y‖ ∧ ‖y - L x‖ ≤ c * ‖y‖) :
    Surjective L := by
  choose g hg hg' using step
  intro y
  let f z := z - L (g z)
  have hn (n : ℕ) : ‖f^[n] y‖ ≤ c ^ n * ‖y‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iterate_succ_apply', pow_succ', mul_assoc]
      exact (hg' _).trans (mul_le_mul_of_nonneg_left ih hc)
  let u (n : ℕ) := g (f^[n] y)
  have hu (n : ℕ) : ‖u n‖ ≤ c ^ n * (M * ‖y‖) := by
    rw [mul_left_comm]
    exact (hg _).trans (mul_le_mul_of_nonneg_left (hn n) hM)
  have hs : Summable u :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one hc hc').mul_right _) hu
  have hsum (n : ℕ) : L (∑ i ∈ Finset.range n, u i) = y - f^[n] y := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, map_add, ih, iterate_succ_apply']
      exact (sub_add _ _ _)
  have ht : Tendsto (fun n ↦ L (∑ i ∈ Finset.range n, u i)) atTop (𝓝 (L (∑' i, u i))) :=
    (hL.tendsto _).comp hs.hasSum.tendsto_sum_nat
  simp only [hsum] at ht
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hc hc').mul_const ‖y‖
  rw [zero_mul] at hlim
  have hz : Tendsto (fun n ↦ f^[n] y) atTop (𝓝 0) := squeeze_zero_norm hn hlim
  refine ⟨∑' i, u i, ?_⟩
  exact (tendsto_nhds_unique ht (tendsto_const_nhds.sub hz)).trans (sub_zero _)

end Iteration

section Coefficients
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [IsUltrametricDist E] [IsUltrametricDist F] [CompleteSpace E]

/-- It suffices to approximate elements of a generating set, provided
finite sums of generators approximate every value with norm control. -/
theorem onto_of_terms (L : E →+ F) (hL : Continuous L)
    {M c : ℝ} (hM : 0 ≤ M) (hc : 0 ≤ c) (hc' : c < 1)
    (G : Set F)
    (expand : ∀ y : F, ∃ (n : ℕ) (v : Fin n → F), (∀ i, v i ∈ G) ∧
      (∀ i, ‖v i‖ ≤ ‖y‖) ∧ ‖y - ∑ i, v i‖ ≤ c * ‖y‖)
    (step : ∀ y ∈ G, ∃ x, ‖x‖ ≤ M * ‖y‖ ∧ ‖y - L x‖ ≤ c * ‖y‖) :
    Surjective L := by
  apply onto_of_approx L hL hM hc hc'
  intro y
  obtain ⟨n, v, hv, hv', h⟩ := expand y
  choose x hx hx' using fun i ↦ step (v i) (hv i)
  refine ⟨∑ i, x i, ?_, ?_⟩
  · exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (mul_nonneg hM (norm_nonneg _)) fun i _ ↦
        (hx i).trans (mul_le_mul_of_nonneg_left (hv' i) hM)
  have herr : ‖∑ i, (v i - L (x i))‖ ≤ c * ‖y‖ :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hc (norm_nonneg _))
      fun i _ ↦ (hx' i).trans (mul_le_mul_of_nonneg_left (hv' i) hc)
  rw [Finset.sum_sub_distrib] at herr
  rw [map_sum, ← sub_add_sub_cancel y (∑ i, v i)]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h herr)

end Coefficients

section Difference
variable {B C D ι : Type} [NormedCommRing B] [NormedCommRing C] [NormedCommRing D]
    [IsUltrametricDist B] [IsUltrametricDist C] [IsUltrametricDist D]
    [CompleteSpace B] [CompleteSpace C] [Finite ι]

/-- With finitely many free basis monomials e i it suffices to handle
a single scalar term. Density supplies approximations for the e i with
a uniform bound because their number is finite. -/
theorem difference_of_scalar_terms {p : B →+* D} {q : C →+* D}
    (hp : Endpoint p) (hq : Endpoint q) {M c : ℝ} (hM : 0 < M) (hc : 0 < c) (hc' : c < 1)
    (e : ι → D) (he : ∀ i, ‖e i‖ ≤ 1) (G : Set D)
    (expand : ∀ y : D, ∃ (n : ℕ) (j : Fin n → ι) (v : Fin n → D),
      (∀ i, v i ∈ G ∧ ‖v i‖ = ‖e (j i) * v i‖) ∧ (∀ i, ‖v i‖ ≤ ‖y‖) ∧
      ‖y - ∑ i, e (j i) * v i‖ ≤ c * ‖y‖)
    (step : ∀ y ∈ G, ∃ b d, ‖b‖ ≤ M * ‖y‖ ∧ ‖d‖ ≤ M * ‖y‖ ∧
      ‖y - (p b - q d)‖ ≤ c * ‖y‖) :
    ∀ y, ∃ b d, p b - q d = y := by
  choose u hu using fun i ↦ hp.dense.exists_dist_lt (e i) (div_pos hc hM)
  choose v hv using fun i ↦ hq.dense.exists_dist_lt (e i) (div_pos hc hM)
  obtain ⟨K, hK⟩ := (Set.finite_range (fun i ↦ max ‖u i‖ ‖v i‖)).bddAbove
  let L : B × C →+ D :=
    p.toAddMonoidHom.comp (.fst B C) - q.toAddMonoidHom.comp (.snd B C)
  have hL : Continuous L :=
    (hp.continuous.comp continuous_fst).sub (hq.continuous.comp continuous_snd)
  let S := {x : D | ∃ (i : ι) (y : D), y ∈ G ∧ e i * y = x ∧ ‖y‖ ≤ ‖x‖}
  have hex : ∀ y : D, ∃ (n : ℕ) (w : Fin n → D), (∀ i, w i ∈ S) ∧
      (∀ i, ‖w i‖ ≤ ‖y‖) ∧ ‖y - ∑ i, w i‖ ≤ c * ‖y‖ := by
    intro y
    obtain ⟨n, j, a, ha, ha', hy⟩ := expand y
    have hl (i : Fin n) : ‖e (j i) * a i‖ ≤ ‖a i‖ :=
      (norm_mul_le_of_le (he (j i)) le_rfl).trans (one_mul _).le
    refine ⟨n, fun i ↦ e (j i) * a i, ?_, fun i ↦ (hl i).trans (ha' i), hy⟩
    intro i
    exact ⟨j i, a i, (ha i).1, rfl, (ha i).2.le⟩
  let K' := max K 0
  have hk' : 0 ≤ K' := le_max_right _ _
  suffices Surjective L by
    intro y
    obtain ⟨⟨b, d⟩, h⟩ := this y
    exact ⟨b, d, h⟩
  have : IsUltrametricDist (B × C) := by
    apply IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
    intro a b
    simp only [Prod.norm_def, Prod.fst_add, Prod.snd_add]
    exact max_le
      ((IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le_max (le_max_left _ _) (le_max_left _ _)))
      ((IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le_max (le_max_right _ _) (le_max_right _ _)))
  apply onto_of_terms L hL (mul_nonneg hk' hM.le) hc.le hc' S hex
  rintro _ ⟨i, y, hy, rfl, hnorm⟩
  obtain ⟨b, d, hb, hd, hres⟩ := step y hy
  have hk : max ‖u i‖ ‖v i‖ ≤ K' :=
    (hK (Set.mem_range_self i)).trans (le_max_left _ _)
  refine ⟨(u i * b, v i * d), ?_, ?_⟩
  · rw [Prod.norm_def, mul_assoc]
    have hW := mul_le_mul_of_nonneg_left hnorm hM.le
    exact max_le (norm_mul_le_of_le (max_le_iff.mp hk).1 (hb.trans hW))
      (norm_mul_le_of_le (max_le_iff.mp hk).2 (hd.trans hW))
  have h₁ : ‖e i * (y - (p b - q d))‖ ≤ c * ‖y‖ :=
    (norm_mul_le_of_le (he i) hres).trans (one_mul _).le
  have h₂ : ‖(e i - p (u i)) * p b‖ ≤ c * ‖y‖ := by
    have h := hu i
    rw [dist_eq_norm] at h
    have h' := norm_mul_le_of_le h.le ((hp.norm_le _).trans hb)
    rw [← mul_assoc, div_mul_cancel₀ _ hM.ne'] at h'
    exact h'
  have h₃ : ‖(e i - q (v i)) * q d‖ ≤ c * ‖y‖ := by
    have h := hv i
    rw [dist_eq_norm] at h
    have h' := norm_mul_le_of_le h.le ((hq.norm_le _).trans hd)
    rw [← mul_assoc, div_mul_cancel₀ _ hM.ne'] at h'
    exact h'
  have hEq : e i * y - L (u i * b, v i * d) =
      e i * (y - (p b - q d)) + ((e i - p (u i)) * p b + -((e i - q (v i)) * q d)) := by
    change e i * y - (p (u i * b) - q (v i * d)) = _
    rw [map_mul, map_mul]
    ring
  rw [hEq]
  apply le_trans _ (mul_le_mul_of_nonneg_left hnorm hc.le)
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h₁
    ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le h₂ (by rw [norm_neg]; exact h₃))))

end Difference
end ScottishThirty.Patching
