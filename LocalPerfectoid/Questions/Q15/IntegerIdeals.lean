module
public import LocalPerfectoid.Questions.Q15.BoundedIdeals
public import TauCeti.Topology.MetricSpace.Ultra.Completion
public import TauCeti.Topology.MetricSpace.SphericallyComplete
public import TauCeti.Topology.Algebra.Valued.Integer

/-! # Bounded ideal chains over the integer ring of a dense subfield -/

@[expose] public section
noncomputable section
namespace ScottishFifteen

open TauCeti Metric UniformSpace IsUltrametricDist
open scoped NormedField Valued

set_option maxHeartbeats 1000000

variable {K : Type} [NormedField K] [IsUltrametricDist K]

private theorem ideal_ball (I : Ideal (Valued.integer K)) (hi : I.FG) :
    ∃ b : Valued.integer K, ∀ x : Valued.integer K, x ∈ I ↔ ‖(x : K)‖ ≤ ‖(b : K)‖ := by
  have := IsBezout.isPrincipal_of_FG I hi
  let b := Submodule.IsPrincipal.generator I
  have he : Ideal.span {b} = I := Submodule.IsPrincipal.span_singleton_generator I
  refine ⟨b,fun x ↦ ?_⟩
  rw [← he,Ideal.mem_span_singleton,Valued.integer.dvd_iff_norm_le]

/-- When the radii are bounded below by a positive number, a common point
in the completion can be replaced by a sufficiently close point of the field. -/
private theorem intersect_balls [SphericallyCompleteSpace (Completion K)]
    (a : ℕ → K) (r : ℕ → ℝ) (hr : Antitone r)
    (ha : ∀ i j, i ≤ j → dist (a j) (a i) ≤ r i)
    (he : ∃ ε : ℝ, 0 < ε ∧ ∀ i, ε ≤ r i) :
    ∃ x : K, ∀ i, dist x (a i) ≤ r i := by
  obtain ⟨ε,hε,hε'⟩ := he
  let b : ℕ → Completion K := fun i ↦ a i
  obtain ⟨y,hy⟩ := SphericallyCompleteSpace.nonempty_iInter_closedBall (c := b)
    (r := r) (fun i ↦ hε.le.trans (hε' i)) (by
      intro i j hij
      have hij' : b j ∈ closedBall (b i) (r i) := by
        rw [mem_closedBall,show dist (b j) (b i) = _ from Completion.dist_eq (a j) (a i)]
        exact ha i j hij
      change closedBall (b j) (r j) ⊆ closedBall (b i) (r i)
      rw [closedBall_eq_of_mem hij']
      exact closedBall_subset_closedBall (hr hij))
  obtain ⟨x,hx⟩ := Metric.denseRange_iff.mp Completion.denseRange_coe y ε hε
  refine ⟨x,fun i ↦ ?_⟩
  rw [← Completion.dist_eq]
  apply (IsUltrametricDist.dist_triangle_max _ y _).trans
  exact max_le ((dist_comm _ _).trans_le (hx.le.trans (hε' i))) (Set.mem_iInter.mp hy i)

/-- With full real value group and spherically complete completion the integer
ring satisfies both bounded chain conditions in rank one. -/
theorem boundedIdeals_integer (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    [SphericallyCompleteSpace (Completion K)] (hK : ∀ r : ℝ, 0 < r → ∃ x : K, ‖x‖ = r) :
    BoundedIdeals (Valued.integer K) := by
  intro L hl hfg d hd hlow
  choose b hb using fun i ↦ ideal_ball (L i) (hfg i)
  let r : ℕ → ℝ := fun i ↦ ‖(b i : K)‖
  have hm (i) : b i ∈ L i := (hb i _).mpr le_rfl
  have hr : Antitone r := fun i j hij ↦ (hb i _).mp (hl hij (hm j))
  have h1 (i) : r i ≤ 1 := Valued.integer.mem_iff_norm_le_one.mp (b i).property
  have h0 (i) : 0 ≤ r i := norm_nonneg _
  constructor
  · have hbb : BddBelow (Set.range r) := ⟨0,by rintro _ ⟨i,rfl⟩; exact h0 i⟩
    have he : ∃ x : K, ‖x‖ = ⨅ i, r i := by
      rcases (le_ciInf h0).eq_or_lt with h|h
      · exact ⟨0,(norm_zero).trans h⟩
      · exact hK _ h
    obtain ⟨x,hx⟩ := he
    let z : Valued.integer K := ⟨x,Valued.integer.mem_iff_norm_le_one.mpr
      (hx.trans_le ((ciInf_le hbb 0).trans (h1 0)))⟩
    have eq : (⨅ i, L i) = Ideal.span {z} := by
      ext a
      rw [Ideal.mem_iInf,Ideal.mem_span_singleton,Valued.integer.dvd_iff_norm_le,
        show ‖(z:K)‖ = _ from hx]
      exact ⟨fun ha ↦ le_ciInf fun i ↦ (hb i a).mp (ha i),
        fun ha i ↦ (hb i a).mpr (ha.trans (ciInf_le hbb i))⟩
    rw [eq]
    exact Submodule.fg_span_singleton _
  · intro a ha
    have he (i j : ℕ) (hij : i ≤ j) : dist (a j : K) (a i : K) ≤ r i := by
      rw [dist_eq_norm]
      exact (hb i _).mp (ha i j hij)
    by_cases hz : (b 0 : K) = 0
    · refine ⟨a 0,fun i ↦ ?_⟩
      have h := he 0 i (Nat.zero_le _)
      rw [show r 0 = 0 from (congrArg norm hz).trans norm_zero] at h
      have hai : a i = a 0 := Subtype.ext (dist_le_zero.mp h)
      rw [hai,sub_self]
      exact Ideal.zero_mem _
    have hd0 : (d:K) ≠ 0 := fun h ↦ hd (Subtype.ext h)
    obtain ⟨x,hx⟩ := intersect_balls (fun i ↦ (a i : K)) r hr he
      ⟨‖(d:K) * (b 0:K)‖,norm_pos_iff.mpr (mul_ne_zero hd0 hz),
        fun i ↦ (hb i _).mp (hlow i _ (hm 0))⟩
    have hx1 : ‖x‖ ≤ 1 := by
      rw [← sub_add_cancel x (a 0 : K)]
      exact (norm_add_le_max _ _).trans (max_le
        ((dist_eq_norm x _ ▸ hx 0).trans (h1 0))
        (Valued.integer.mem_iff_norm_le_one.mp (a 0).property))
    refine ⟨⟨x,Valued.integer.mem_iff_norm_le_one.mpr hx1⟩,fun i ↦ (hb i _).mpr ?_⟩
    exact (dist_eq_norm x (a i : K)).symm.trans_le (hx i)

end ScottishFifteen
end
