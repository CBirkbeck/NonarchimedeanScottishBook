module

public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm

/-!
# Comparing ring norms at zero

For ring norms, comparing the induced topologies only requires estimates at
zero. The same estimates compare the uniformities, so completeness transfers.
-/

public section

namespace ScottishBookUniform

variable {A : Type*} [Ring A] (N M : RingNorm A)

private theorem ringNorm_dist (x y : A) :
    @dist A N.toNormedRing.toDist x y = N (x - y) := by
  let : NormedRing A := N.toNormedRing
  exact dist_eq_norm x y

private theorem balls_of_topology_le
    (h : N.toNormedRing.toUniformSpace.toTopologicalSpace ≤
      M.toNormedRing.toUniformSpace.toTopologicalSpace) :
    ∀ ε > 0, ∃ δ > 0, ∀ x, N x < δ → M x < ε := by
  intro ε hε
  obtain ⟨δ, hδ, hdist⟩ := (@Metric.continuous_iff A A N.toNormedRing.toPseudoMetricSpace
    M.toNormedRing.toPseudoMetricSpace id).mp (continuous_id_iff_le.mpr h) 0 ε hε
  refine ⟨δ, hδ, fun x => ?_⟩
  simpa only [id_eq, ringNorm_dist, sub_zero] using hdist x

private theorem uniformity_le_of_balls
    (h : ∀ ε > 0, ∃ δ > 0, ∀ x, N x < δ → M x < ε) :
    N.toNormedRing.toUniformSpace ≤ M.toNormedRing.toUniformSpace := by
  apply UniformSpace.le_def.mpr
  apply Filter.tendsto_id'.mp
  apply (@Metric.uniformContinuous_iff A A N.toNormedRing.toPseudoMetricSpace
    M.toNormedRing.toPseudoMetricSpace id).mpr
  intro ε hε
  obtain ⟨δ, hδ, hlt⟩ := h ε hε
  refine ⟨δ, hδ, fun x y => ?_⟩
  rw [ringNorm_dist, ringNorm_dist]
  exact hlt (x - y)

/-- The topologies induced by two ring norms agree precisely when each norm
can be made arbitrarily small by requiring the other one to be small. -/
theorem ringNorm_topology_eq_iff :
    N.toNormedRing.toUniformSpace.toTopologicalSpace =
      M.toNormedRing.toUniformSpace.toTopologicalSpace ↔
    (∀ ε > 0, ∃ δ > 0, ∀ x, N x < δ → M x < ε) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ x, M x < δ → N x < ε) := by
  constructor
  · exact fun h => ⟨balls_of_topology_le N M h.le, balls_of_topology_le M N h.ge⟩
  · rintro ⟨h, h'⟩
    exact congrArg (@UniformSpace.toTopologicalSpace A)
      (le_antisymm (uniformity_le_of_balls N M h) (uniformity_le_of_balls M N h'))

/-- On a ring, topologically equivalent norms give the same uniformity. -/
theorem ringNorm_uniformity_eq
    (h : N.toNormedRing.toUniformSpace.toTopologicalSpace =
      M.toNormedRing.toUniformSpace.toTopologicalSpace) :
    N.toNormedRing.toUniformSpace = M.toNormedRing.toUniformSpace := by
  obtain ⟨h₁, h₂⟩ := (ringNorm_topology_eq_iff N M).mp h
  exact le_antisymm (uniformity_le_of_balls N M h₁) (uniformity_le_of_balls M N h₂)

/-- Completeness transfers along equality of the induced topologies. -/
theorem ringNorm_complete
    (h : N.toNormedRing.toUniformSpace.toTopologicalSpace =
      M.toNormedRing.toUniformSpace.toTopologicalSpace) :
    @CompleteSpace A N.toNormedRing.toUniformSpace →
      @CompleteSpace A M.toNormedRing.toUniformSpace := by
  rw [ringNorm_uniformity_eq N M h]
  exact id

end ScottishBookUniform
