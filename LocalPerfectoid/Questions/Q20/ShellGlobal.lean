module
public import LocalPerfectoid.Questions.Q20.ShellPrefix

/-! # Exact global gluing by approximation on the base -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell
open Filter Topology IsUltrametricDist

variable {A Z : Type} [NormedCommRing A] [NormedCommRing Z]
    {E F : ℕ → Type} [∀ i, NormedCommRing (E i)] [∀ i, NormedCommRing (F i)]
    {U V : ℕ → Type} [∀ i, NormedCommRing (U i)] [∀ i, NormedCommRing (V i)]
    {a : ∀ i, A →+* E i} {z : A →+* Z}

/-- The closed fibre and all the shell restrictions detect the norm.
Using closed balls avoids any condition on the norm of the unit. -/
def DetectsNorm (a : ∀ i, A →+* E i) (z : A →+* Z) : Prop :=
  ∀ x : A, ∀ r : ℝ, ‖x‖ ≤ r ↔ ‖z x‖ ≤ r ∧ ∀ i, ‖a i x‖ ≤ r

theorem DetectsNorm.ext (h : DetectsNorm a z) {x y : A} (hz : z x = z y)
    (ha : ∀ i, a i x = a i y) : x = y := by
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  rw [h]
  simp only [map_sub, hz, ha, sub_self, norm_zero, le_refl, implies_true, and_self]

theorem DetectsNorm.of_isometry {B : Type} [NormedCommRing B] {b : ∀ i, B →+* E i}
    {w : B →+* Z} (h : DetectsNorm b w) {j : A →+* B} (hj : Isometry j) :
    DetectsNorm (fun i ↦ (b i).comp j) (w.comp j) := by
  intro x r
  have he := hj.dist_eq x 0
  rw [map_zero, dist_zero_right, dist_zero_right] at he
  rw [← he]
  exact h _ _

variable [CompleteSpace A] [IsUltrametricDist Z] [∀ i, IsUltrametricDist (E i)]

private lemma ultra_sub_bound {B : Type} [NormedCommRing B] [IsUltrametricDist B]
    (x y : B) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg]
  exact (norm_add_le_max _ _).trans (by rw [norm_neg])

/-- Uniform approximation on all pieces at once gives a global section. -/
theorem DetectsNorm.closed (h : DetectsNorm a z) (x : ∀ i, E i) (w : Z)
    (ht : ∀ ε : ℝ, 0 < ε → ∃ b : A, ‖z b - w‖ ≤ ε ∧ ∀ i, ‖a i b - x i‖ ≤ ε) :
    ∃ b : A, z b = w ∧ ∀ i, a i b = x i := by
  obtain ⟨ε, _, hε, hlim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose u hz hu using fun n ↦ ht (ε n) (hε n)
  have hc : CauchySeq u := by
    refine Metric.cauchySeq_iff.mpr fun δ hδ ↦ ?_
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hδ))
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    apply lt_of_le_of_lt _ (max_lt (show ε m < δ from hN m hm) (show ε n < δ from hN n hn))
    rw [h]
    constructor
    · rw [map_sub, ← sub_sub_sub_cancel_right _ _ w]
      exact (ultra_sub_bound _ _).trans (max_le_max (hz m) (hz n))
    · intro i
      rw [map_sub, ← sub_sub_sub_cancel_right _ _ (x i)]
      exact (ultra_sub_bound _ _).trans (max_le_max (hu m i) (hu n i))
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete hc
  have agree {B : Type} [NormedCommRing B] (f : A →+* B) (y : B) (hf : ∀ b, ‖f b‖ ≤ ‖b‖)
      (hy : ∀ n, ‖f (u n) - y‖ ≤ ε n) : f b = y := by
    have hf' : Continuous f := (LipschitzWith.mk_one fun s t ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]; exact hf _).continuous
    apply sub_eq_zero.mp
    apply norm_le_zero_iff.mp
    exact le_of_tendsto_of_tendsto' (((hf'.tendsto b).comp hb).sub tendsto_const_nhds).norm
      hlim hy
  exact ⟨b, agree z w (fun c ↦ ((h c _).mp le_rfl).1) hz,
    fun i ↦ agree (a i) (x i) (fun c ↦ ((h c _).mp le_rfl).2 i) (fun n ↦ hu n i)⟩

variable {L : ∀ i, E i →+* F i} {R : ∀ i, E (i + 1) →+* F i} {M : ℝ}

/-- A matching family decaying towards the closed fibre extends uniquely by
zero. Neither the prefix rings nor the annuli need be complete. -/
theorem BaseCuts.glue_zero (D : BaseCuts U V a z L R M) (hm : 0 ≤ M) (h : DetectsNorm a z)
    (x : ∀ i, E i) (hx : ∀ i, L i (x i) = R i (x (i + 1)))
    (ht : Tendsto (fun i ↦ ‖x i‖) atTop (𝓝 0)) :
    ∃! b : A, z b = 0 ∧ ∀ i, a i b = x i := by
  obtain ⟨b, hb⟩ := h.closed x 0 (fun _ hε ↦ by
    simp only [sub_zero]
    exact D.approximate hm x hx ht hε)
  exact ⟨b, hb, fun c hc ↦ h.ext (hc.1.trans hb.1.symm) (fun i ↦ (hc.2 i).trans (hb.2 i).symm)⟩

end ScottishTwenty.Shell
end
