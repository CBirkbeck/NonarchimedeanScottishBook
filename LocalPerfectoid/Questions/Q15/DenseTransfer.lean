module

public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Topology.MetricSpace.Completion
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Ultra
public import TauCeti.Topology.MetricSpace.SphericallyComplete

/-! # Spherical completeness after completion of a dense subfield -/

@[expose] public section
noncomputable section
namespace ScottishFifteen

open TauCeti UniformSpace IsUltrametricDist Metric

variable {K : Type} [NormedField K]

/-- The proper dense subfield is incomplete, but its completion is
isometric to the spherically complete ambient field. -/
theorem dense_transfer [SphericallyCompleteSpace K] (L : Subfield K) (h : Dense (L : Set K))
    (hne : L ≠ ⊤) : ¬ CompleteSpace L ∧ SphericallyCompleteSpace (Completion L) := by
  have hi : Isometry ((↑) : L → K) := isometry_subtypeVal (s := (L : Set K))
  have hd : DenseRange ((↑) : L → K) := denseRange_subtypeVal.mpr h
  constructor
  · intro hc
    apply hne
    apply top_unique
    intro x _
    have hr : x ∈ Set.range ((↑) : L → K) := by
      rw [← hi.isClosedEmbedding.isClosed_range.closure_eq]
      exact hd x
    obtain ⟨y, rfl⟩ := hr
    exact y.property
  have := SphericallyCompleteSpace.completeSpace K
  let f := Completion.extension ((↑) : L → K)
  have hf : Isometry f := hi.completion_extension
  have hfd : DenseRange f := by
    have he : f ∘ ((↑) : L → Completion L) = ((↑) : L → K) :=
      funext (Completion.extension_coe hi.uniformContinuous)
    exact DenseRange.of_comp (he.symm ▸ hd : DenseRange (f ∘ ((↑) : L → Completion L)))
  have hs : Function.Surjective f := by
    intro x
    change x ∈ Set.range f
    rw [← hf.isClosedEmbedding.isClosed_range.closure_eq]
    exact hfd x
  exact (hf.sphericallyCompleteSpace_iff hs).mpr inferInstance

/-- In an ultrametric field every positive norm is attained already on
each dense subfield. -/
theorem full_of_dense [IsUltrametricDist K] (L : Subfield K) (h : Dense (L : Set K))
    (hK : ∀ r : ℝ, 0 < r → ∃ x : K, ‖x‖ = r) :
    ∀ r : ℝ, 0 < r → ∃ x : L, ‖x‖ = r := by
  intro r hr
  obtain ⟨x, hx⟩ := hK r hr
  obtain ⟨y, hy, hy'⟩ := h.exists_dist_lt x hr
  have he : ‖x + -y‖ < max ‖x‖ ‖ - y‖ :=
    (by rw [← sub_eq_add_neg, ← dist_eq_norm]; exact hy'.trans_le
          (hx.symm.trans_le (le_max_left _ _)))
  have hxy := norm_eq_of_add_norm_lt_max he
  rw [norm_neg] at hxy
  exact ⟨⟨y, hy⟩, hxy.symm.trans hx⟩

end ScottishFifteen
end
