module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.FieldTheory.Perfect
public import TauCeti.Topology.MetricSpace.SphericallyComplete

/-! # Frobenius on a spherically complete field from strict approximation -/

@[expose] public section
noncomputable section
namespace ScottishFifteen.Hahn

open Metric TauCeti IsUltrametricDist

theorem perfect_of_approx (p : ℕ) [hp : Fact p.Prime]
    (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CharP K p]
    [SphericallyCompleteSpace K]
    (h : ∀ x : K, x ≠ 0 → ∃ t : K, ‖x - t ^ p‖ < ‖x‖) : PerfectRing K p := by
  apply PerfectRing.ofSurjective
  intro x
  let r := fun a : K ↦ ‖x - a ^ p‖ ^ (p : ℝ)⁻¹
  have hr (a) : 0 ≤ r a := Real.rpow_nonneg (norm_nonneg _) _
  have he (a) : r a ^ p = ‖x - a ^ p‖ := Real.rpow_inv_natCast_pow (norm_nonneg _) hp.out.ne_zero
  have hd (a b : K) : dist a b ^ p = ‖(x - b ^ p) - (x - a ^ p)‖ := by
    rw [dist_eq_norm, ← norm_pow, sub_pow_char, sub_sub_sub_cancel_left]
  obtain ⟨z, hz⟩ := SphericallyCompleteSpace.nonempty_iInter_closedBall_of_dist_le_max
    (c := id) (r := r) (by
      intro a b
      apply (pow_le_pow_iff_left₀ dist_nonneg (le_max_of_le_left (hr a)) hp.out.ne_zero).mp
      rw [id_eq, id_eq, hd]
      have hdiff := norm_add_le_max (x - b ^ p) (-(x - a ^ p))
      rw [norm_neg, ← sub_eq_add_neg] at hdiff
      exact hdiff.trans
        (max_le ((he b).symm.trans_le (pow_le_pow_left₀ (hr b) (le_max_right _ _) _))
          ((he a).symm.trans_le (pow_le_pow_left₀ (hr a) (le_max_left _ _) _))))
  refine ⟨z, ?_⟩
  change z ^ p = x
  by_contra hz'
  obtain ⟨t, ht⟩ := h _ (sub_ne_zero.mpr (Ne.symm hz'))
  have hmin : dist z (z + t) ≤ r (z + t) := Set.mem_iInter.mp hz (z + t)
  rw [dist_eq_norm, show z - (z + t) = -t by abel, norm_neg] at hmin
  have hmin' := pow_le_pow_left₀ (norm_nonneg _) hmin p
  rw [he, add_pow_char, sub_add_eq_sub_sub, ← norm_pow] at hmin'
  exact ht.not_ge (by
    simpa only [sub_add_cancel] using
      (norm_add_le_max (x - z ^ p - t ^ p) (t ^ p)).trans (max_le le_rfl hmin'))

end ScottishFifteen.Hahn
end
