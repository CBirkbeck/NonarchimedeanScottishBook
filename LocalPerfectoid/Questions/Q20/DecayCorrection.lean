module
public import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.Normed.Group.Continuity
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Correcting differences on successive annuli -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell
open Filter Topology IsUltrametricDist

/-- Propagation of an error with a new input at each stage. -/
theorem decay {B q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) {x y : ℕ → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hz : x 0 ≤ y 0) (hb : ∀ i, y i ≤ B)
    (hy : Tendsto y atTop (𝓝 0)) (he : ∀ i, x (i + 1) ≤ max (y (i + 1)) (q * x i)) :
    (∀ i, x i ≤ B) ∧ Tendsto x atTop (𝓝 0) := by
  have leq (i : ℕ) : x i ≤ B := by
    induction i with
    | zero => exact hz.trans (hb _)
    | succ i ih =>
      exact (he i).trans (max_le (hb _) ((mul_le_of_le_one_left (hx _) hq'.le).trans ih))
  refine ⟨leq, tendsto_order.mpr ⟨fun b h ↦ Eventually.of_forall (fun i ↦ h.trans_le (hx i)), ?_⟩⟩
  intro b h
  have heps := half_pos h
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hy.eventually (gt_mem_nhds heps))
  have htail (k : ℕ) : x (N + k) ≤ max (b / 2) (q ^ k * B) := by
    induction k with
    | zero => simpa using (leq N).trans (le_max_right (b / 2) B)
    | succ k ih =>
      rw [Nat.add_succ, pow_succ', mul_assoc]
      refine (he _).trans (max_le ((hN _ (by omega)).le.trans (le_max_left _ _)) ?_)
      refine (mul_le_mul_of_nonneg_left ih hq).trans ?_
      rw [mul_max_of_nonneg _ _ hq]
      exact max_le_max (mul_le_of_le_one_left heps.le hq'.le) le_rfl
  have hl : Tendsto (fun k : ℕ ↦ q ^ k * B) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').mul_const B
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hl.eventually (gt_mem_nhds h))
  refine eventually_atTop.2 ⟨N + K, fun i hi ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show N ≤ i by omega)
  exact (htail k).trans_lt (max_lt (half_lt_self h) (hK _ (by omega)))

variable {E F : ℕ → Type} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, CompleteSpace (E i)] [∀ i, IsUltrametricDist (E i)]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, IsUltrametricDist (F i)]

private theorem series {M : ℝ} (hm : 0 ≤ M) {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0))
    (x : ∀ _ : ℕ, ∀ j, E j)
    (hx : ∀ i j, ‖x i j‖ ≤ b i) (hf : ∀ i j, i + 1 < j → x i j = 0)
    (hm' : ∀ i, b i ≤ M) :
    ∃ a : ∀ j, E j, (∀ j, HasSum (fun i ↦ x i j) (a j)) ∧
      (∀ j, ‖a j‖ ≤ M) ∧ Tendsto (fun j ↦ ‖a j‖) atTop (𝓝 0) := by
  have hs (j : ℕ) : Summable (fun i ↦ x i j) := by
    rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop,
      tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ hx i j) hb
  let a (j) := ∑' i, x i j
  have ha (j) : HasSum (fun i ↦ x i j) (a j) := (hs j).hasSum
  have bound (j : ℕ) {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, ‖x i j‖ ≤ c) : ‖a j‖ ≤ c :=
    le_of_tendsto' (ha j).tendsto_sum_nat.norm fun _ ↦
      norm_sum_le_of_forall_le_of_nonneg hc (fun i _ ↦ h i)
  refine ⟨a, ha, fun j ↦ bound j hm fun i ↦ (hx i j).trans (hm' i), ?_⟩
  refine tendsto_order.mpr ⟨fun b h ↦ Eventually.of_forall (fun i ↦ h.trans_le (norm_nonneg _)), ?_⟩
  intro c hc
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hb.eventually (gt_mem_nhds (half_pos hc)))
  refine eventually_atTop.2 ⟨N + 2, fun j hj ↦
    (bound j (half_pos hc).le ?_).trans_lt (half_lt_self hc)⟩
  intro i
  by_cases hi : N ≤ i
  · exact (hx i j).trans (hN _ hi).le
  rw [hf _ _ (by omega), norm_zero]
  exact (half_pos hc).le

variable (L : ∀ i, E i →+ F i) (R : ∀ i, E (i + 1) →+ F i)

/-- Difference of adjacent sections on an overlap. -/
def diff (x : ∀ j, E j) (i : ℕ) : F i := L i (x i) - R i (x (i + 1))

/-- A quantitative solution of the adjacent difference equations on
null families. The correction at step i extends over the whole previous
union and the next annulus. Its discrepancy at the next boundary need
only be strictly smaller by a fixed factor. -/
theorem correct (hL : ∀ i, Continuous (L i)) (hR : ∀ i, Continuous (R i))
    {M q : ℝ} (hm : 0 ≤ M) (hq : 0 ≤ q) (hq' : q < 1)
    (split : ∀ (i : ℕ) (w : F i), ∃ x : ∀ j, E j, (∀ j, ‖x j‖ ≤ M * ‖w‖) ∧
      (∀ j, i + 1 < j → x j = 0) ∧ (∀ j, j < i → diff L R x j = 0) ∧
      diff L R x i = w ∧ ‖diff L R x (i + 1)‖ ≤ q * ‖w‖)
    (z : ∀ i, F i) (hz : Tendsto (fun i ↦ ‖z i‖) atTop (𝓝 0))
    {B : ℝ} (hb : ∀ i, ‖z i‖ ≤ B) :
    ∃ x : ∀ j, E j, diff L R x = z ∧ (∀ j, ‖x j‖ ≤ M * B) ∧
      Tendsto (fun j ↦ ‖x j‖) atTop (𝓝 0) := by
  choose t ht hzero hprev hcur hnext using split
  let u : ∀ i, F i := Nat.rec (motive := F) (z 0)
    (fun i w ↦ z (i + 1) - diff L R (t i w) (i + 1))
  let x (i : ℕ) := t i (u i)
  have he (i) : u (i + 1) = z (i + 1) - diff L R (x i) (i + 1) := rfl
  have hh (i) : ‖u (i + 1)‖ ≤ max ‖z (i + 1)‖ (q * ‖u i‖) := by
    rw [he, sub_eq_add_neg]
    refine (norm_add_le_max _ _).trans (max_le_max le_rfl ?_)
    rw [norm_neg]
    exact hnext i (u i)
  obtain ⟨hu, hu'⟩ := decay hq hq' (x := fun i ↦ ‖u i‖) (fun _ ↦ norm_nonneg _)
    le_rfl hb hz hh
  have hM : Tendsto (fun i ↦ M * ‖u i‖) atTop (𝓝 0) := by simpa using hu'.const_mul M
  obtain ⟨a, ha, hb', hc⟩ := series (mul_nonneg hm ((norm_nonneg _).trans (hb 0))) hM x
    (fun i ↦ ht i _) (fun i ↦ hzero i _) (fun i ↦ mul_le_mul_of_nonneg_left (hu i) hm)
  refine ⟨a, ?_, hb', hc⟩
  funext j
  have hd : HasSum (fun i ↦ diff L R (x i) j) (diff L R a j) :=
    ((ha j).map (L j) (hL j)).sub ((ha (j + 1)).map (R j) (hR j))
  apply hd.unique
  cases j with
  | zero =>
    have hs : HasSum (fun i ↦ diff L R (x i) 0) (diff L R (x 0) 0) :=
      hasSum_single 0 fun i hi ↦ hprev i (u i) 0 (by omega)
    rw [show diff L R (x 0) 0 = z 0 from hcur 0 (u 0)] at hs
    exact hs
  | succ j =>
    have hs : HasSum (fun i ↦ diff L R (x i) (j + 1))
        (∑ i ∈ ({j, j + 1} : Finset ℕ), diff L R (x i) (j + 1)) := by
      apply hasSum_sum_of_ne_finset_zero
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      by_cases hij : j + 1 < i
      · exact hprev i (u i) _ hij
      unfold diff
      rw [show x i (j + 1) = 0 from hzero i (u i) _ (by omega),
        show x i (j + 1 + 1) = 0 from hzero i (u i) _ (by omega), map_zero, map_zero, sub_zero]
    rw [Finset.sum_insert (by simp), Finset.sum_singleton,
      show diff L R (x (j + 1)) (j + 1) = u (j + 1) from hcur _ _, he, add_sub_cancel] at hs
    exact hs

end ScottishTwenty.Shell
end
