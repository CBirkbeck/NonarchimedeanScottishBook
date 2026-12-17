module

public import LocalPerfectoid.Questions.Q30.Disc
public import Mathlib.RingTheory.MvPowerSeries.Expand

/-!
# Squares in the coefficient ring and on the disc

In characteristic two every coefficient of a square is a square.
Power multiplicativity also makes Frobenius uniformly inducing, so
that the subring of squares is complete in the subspace topology.
-/

@[expose] public section
namespace ScottishThirty.Disc
variable {R : Type} [NormedCommRing R]

theorem entry_square [IsUltrametricDist R] [CharP R 2] (k : ℕ) (f : Series R) :
    ∃ z : R, entry k (f ^ 2) = z ^ 2 := by
  rw [entry_eq, Subring.coe_pow, ← MvPowerSeries.map_frobenius_expand 2 (by decide),
    MvPowerSeries.coeff_map]
  exact ⟨_,rfl⟩

theorem uniformInducing_frobenius {p : ℕ} [ExpChar R p] (h : ∀ x : R, ‖x ^ p‖ = ‖x‖ ^ p) :
    IsUniformInducing (frobenius R p) := by
  apply Metric.isUniformInducing_iff.mpr
  constructor
  · exact uniformContinuous_of_continuousAt_zero _ (continuous_id.pow p).continuousAt
  intro δ hδ
  refine ⟨δ ^ p,pow_pos hδ _,?_⟩
  intro a b hab
  rw [dist_eq_norm,← map_sub,frobenius_def,h,← dist_eq_norm] at hab
  exact lt_of_not_ge fun hle ↦ hab.not_ge (pow_le_pow_left₀ hδ.le hle p)

theorem isClosed_squares [CharP R 2] [CompleteSpace R] (h : ∀ x : R, ‖x ^ 2‖ = ‖x‖ ^ 2) :
    IsClosed ((frobenius R 2).range : Set R) :=
  (uniformInducing_frobenius h).isComplete_range.isClosed

end ScottishThirty.Disc
