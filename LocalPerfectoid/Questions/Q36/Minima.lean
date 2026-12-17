module

public import LocalPerfectoid.Questions.Q36.FiniteTests

/-! # Finite minima converging from above to the distance to the image -/

@[expose] public section
noncomputable section
open Filter Topology

namespace ScottishBookTame

variable {K : Type} [NormedField K] (p : ℕ) [Fact p.Prime] [CharP K p]

theorem passes_succ (t x : K) (r : ℝ) {n : ℕ} (h : Passes p t x r n) :
    Passes p t x r (n + 1) := by
  obtain ⟨A, i, hi⟩ := h
  let B : Fin (n + 1) → Fin (n + 1) → ZMod p :=
    Fin.snoc (α := fun _ ↦ Fin (n + 1) → ZMod p)
      (fun j ↦ Fin.snoc (α := fun _ ↦ ZMod p) (A j) 0) 0
  have hs (j : Fin n) : row p B j.castSucc x = row p A j x := by
    unfold row
    rw [Fin.sum_univ_castSucc]
    simp [B]
  have hz : row p B (Fin.last n) x = 0 := by simp [row, B]
  refine ⟨B, i.castSucc, ?_⟩
  rw [Fin.sum_univ_castSucc, hz, zero_mul, add_zero]
  simp_rw [hs, Fin.val_castSucc]
  exact hi

abbrev RadiusIndex (n : ℕ) := (Fin (n + 1) → Fin (n + 1) → ZMod p) × Fin (n + 1)

def values (t x : K) (n : ℕ) : Finset ℝ := by
  classical
  exact (Finset.univ.filter (fun w : RadiusIndex p n ↦ row p w.1 w.2 x ≠ 0)).image
    (fun w ↦ (‖∑ j, row p w.1 j x * t ^ (p ^ (j : ℕ))‖ / ‖row p w.1 w.2 x‖) ^
      ((↑(p ^ (w.2 : ℕ) : ℕ) : ℝ)⁻¹))

theorem values_nonempty (t x : K) (n : ℕ) : (values p t x n).Nonempty := by
  classical
  let A : Fin (n + 1) → Fin (n + 1) → ZMod p := fun _ j ↦ if j = 0 then 1 else 0
  unfold values
  apply Finset.Nonempty.image
  refine ⟨(A, 0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  simp [row, A]

/-- At stage n take exactly the matrices of size n+1. -/
def testRadius (t x : K) (n : ℕ) : ℝ :=
  (values p t x n).min' (values_nonempty p t x n)

theorem testRadius_nonneg (t x : K) (n : ℕ) : 0 ≤ testRadius p t x n := by
  classical
  apply Finset.le_min'
  intro y hy
  obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp (show y ∈ values p t x n from hy)
  exact Real.rpow_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)) _

private theorem ratio_lt (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) (i : ℕ) {r : ℝ}
    (hr : 0 < r) :
    (a / b) ^ ((↑(p ^ i : ℕ) : ℝ)⁻¹) < r ↔ a < b * r ^ (p ^ i) := by
  have hp := (pow_pos (Fact.out : p.Prime).pos i).ne'
  have hn := div_nonneg ha hb.le
  rw [← pow_lt_pow_iff_left₀ (Real.rpow_nonneg hn _) hr.le hp,
    Real.rpow_inv_natCast_pow hn hp, div_lt_iff₀ hb, mul_comm]

theorem testRadius_lt (t x : K) (n : ℕ) {r : ℝ} (hr : 0 < r) :
    testRadius p t x n < r ↔ Passes p t x r (n + 1) := by
  classical
  constructor
  · intro h
    have hm : testRadius p t x n ∈ values p t x n := Finset.min'_mem _ _
    unfold values at hm
    obtain ⟨⟨A, i⟩, ha, he⟩ := Finset.mem_image.mp hm
    rw [← he] at h
    exact ⟨A, i, (ratio_lt p _ _ (norm_nonneg _) (norm_pos_iff.mpr
      (Finset.mem_filter.mp ha).2) i.val hr).mp h⟩
  · rintro ⟨A, i, h⟩
    have hi : row p A i x ≠ 0 := by
      intro he
      rw [he, norm_zero, zero_mul] at h
      exact (norm_nonneg _).not_gt h
    have hh := (ratio_lt p _ _ (norm_nonneg _) (norm_pos_iff.mpr hi) i.val hr).mpr h
    refine lt_of_le_of_lt (Finset.min'_le _ _ ?_) hh
    unfold values
    exact Finset.mem_image.mpr ⟨(A, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩

theorem testRadius_antitone (t x : K) : Antitone (testRadius p t x) := by
  apply antitone_nat_of_succ_le
  intro n
  apply le_of_forall_gt
  intro r hr
  have h := (testRadius_nonneg p t x n).trans_lt hr
  exact (testRadius_lt p t x _ h).mpr (passes_succ p _ _ _ ((testRadius_lt p t x n h).mp hr))

variable [IsUltrametricDist K] [IsAlgClosed K]

/-- The underlying approximation theorem works for every parameter x, including
those for which no endomorphism has been specified. -/
theorem testRadius_tendsto (t x : K) :
    Tendsto (testRadius p t x) atTop
      (𝓝 (Metric.infDist t {b : K | IsAlgebraic (Subfield.closure ({x} : Set K)) b})) := by
  have hne : {b : K | IsAlgebraic (Subfield.closure ({x} : Set K)) b}.Nonempty :=
    ⟨0, isAlgebraic_zero⟩
  rw [tendsto_order]
  constructor
  · intro r hr
    refine Eventually.of_forall fun n ↦ hr.trans_le ?_
    apply le_of_forall_gt
    intro e he
    have h := (testRadius_nonneg p t x n).trans_lt he
    exact (Metric.infDist_lt_iff hne).mpr
      (passes_near p t x h ((testRadius_lt p t x n h).mp he))
  · intro r hr
    have h := Metric.infDist_nonneg.trans_lt hr
    have hp := eventually_passes p t x h ((Metric.infDist_lt_iff hne).mp hr)
    obtain ⟨m, hm⟩ := eventually_atTop.mp hp
    filter_upwards [eventually_ge_atTop m] with n hn
    exact (testRadius_lt p t x n h).mpr (hm (n + 1) (Nat.le_succ_of_le hn))

end ScottishBookTame

namespace LocalPerfectoid.ScottishBook
open ScottishBookTame
open scoped ScottishBookTame.Model
open ScottishBookTame.Model (K t)

variable (p : ℕ) [Fact p.Prime] (f : K p →+* K p) (hf : Continuous f)

include hf in
theorem problem36_distance_limit :
    Tendsto (testRadius p (t p) (f (t p))) atTop
      (𝓝 (Metric.infDist (t p) (f.fieldRange : Set (K p)))) := by
  rw [fieldRange_eq_closure_alg f hf (Model.t_pos p) (Model.t_lt p) (Model.dense p),
    Metric.infDist_closure]
  exact testRadius_tendsto p _ _

include hf in
theorem problem36_zero_limit :
    Function.Bijective f ↔ Tendsto (testRadius p (t p) (f (t p))) atTop (𝓝 0) := by
  constructor
  · intro h
    have ht := problem36_distance_limit p f hf
    rw [Metric.infDist_zero_of_mem (show t p ∈ (f.fieldRange : Set (K p)) from h.2 _)] at ht
    exact ht
  · intro h
    rw [Function.Bijective, and_iff_right f.injective,
      surjective_iff_mem_closure_alg f hf (Model.t_pos p) (Model.t_lt p) (Model.dense p),
      Metric.mem_closure_iff]
    intro r hr
    obtain ⟨n, hn⟩ := (h.eventually (gt_mem_nhds hr)).exists
    exact passes_near p _ _ hr ((testRadius_lt p _ _ n hr).mp hn)

end LocalPerfectoid.ScottishBook
end
