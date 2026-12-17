module
public import LocalPerfectoid.Questions.Q20.RegionValues

/-! # Uniformly bounded primitives for decaying jumps on concentric shells -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell
open Filter Topology IsUltrametricDist

set_option maxHeartbeats 1000000

variable {A Z : Type} [NormedCommRing A] [NormedCommRing Z]
    {E F : ℕ → Type} [∀ i, NormedCommRing (E i)] [∀ i, NormedCommRing (F i)]
    {U V : ℕ → Type} [∀ i, NormedCommRing (U i)] [∀ i, NormedCommRing (V i)]
    {L : ∀ i, E i →+* F i} {R : ∀ i, E (i+1) →+* F i}
    {a : ∀ i, A →+* E i} {z : A →+* Z} {M : ℝ}

theorem BaseCuts.bounded_correction [∀ i, CompleteSpace (E i)] [∀ i, IsUltrametricDist (E i)]
    (D : BaseCuts U V a z L R M)
    (hl : ∀ i, Continuous (L i)) (hr : ∀ i, Continuous (R i))
    (hu : ∀ i j (h : j < i) u, L j (D.part i j h.le u) = R j (D.part i (j+1) h u))
    (hv : ∀ i j (h : i < j) v, L j (D.tail i j h v) = R j (D.tail i (j+1) (by omega) v))
    (hw : ∀ i v, R i (D.tail i (i+1) (Nat.lt_succ_self i) v) = D.edge i v)
    (μ : ∀ i, F i) (hμ : Tendsto (fun i ↦ ‖μ i‖) atTop (𝓝 0)) :
    ∃ (s : ∀ i, E i) (B : ℝ), (∀ i, ‖s i‖ ≤ B) ∧ ∀ i, L i (s i) - R i (s (i+1)) = μ i := by
  choose u v he hb hb' using fun i ↦ D.split i (μ i)
  let x (i j : ℕ) : E j :=
    if h : j ≤ i then D.part i j h (u i) else D.tail i j (by omega) (v i)
  have hx (i j) : ‖x i j‖ ≤ M * ‖μ i‖ := by
    unfold x
    split
    · exact (D.part_le ..).trans (hb i)
    · exact (D.tail_le ..).trans (hb' i)
  have ht : Tendsto (fun i ↦ M * ‖μ i‖) atTop (𝓝 0) := by simpa using hμ.const_mul M
  have hs (j : ℕ) : Summable (fun i ↦ x i j) := by
    rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero,Nat.cofinite_eq_atTop,
      tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ hx i j) ht
  let s (j) := ∑' i, x i j
  have ha (j) : HasSum (fun i ↦ x i j) (s j) := (hs j).hasSum
  obtain ⟨B,hB⟩ := ht.bddAbove_range
  have hB' (i j) : ‖x i j‖ ≤ B := (hx i j).trans (hB (Set.mem_range_self i))
  refine ⟨s,B,fun j ↦ le_of_tendsto' (ha j).tendsto_sum_nat.norm fun _ ↦
    norm_sum_le_of_forall_le_of_nonneg ((norm_nonneg _).trans (hB' 0 j))
      (fun i _ ↦ hB' i j),fun j ↦ ?_⟩
  apply (((ha j).map (L j) (hl j)).sub ((ha (j+1)).map (R j) (hr j))).unique
  convert hasSum_ite_eq j (μ j) using 1
  funext i
  change L j (x i j) - R j (x i (j+1)) = _
  rcases lt_trichotomy i j with h | rfl | h
  · rw [ite_eq_right h.ne,sub_eq_zero]
    unfold x
    rw [dite_eq_right (by omega),dite_eq_right (by omega),hv]
  · rw [ite_eq_left rfl]
    unfold x
    rw [dite_eq_left le_rfl,dite_eq_right (by omega),hw,he]
  · rw [ite_eq_right h.ne',sub_eq_zero]
    unfold x
    rw [dite_eq_left h.le,dite_eq_left (show j+1 ≤ i from h),hu]

end ScottishTwenty.Shell
end
