module

public import LocalPerfectoid.Questions.Q30.Lifts

/-! # Global lifts of the ordinary Laurent polynomials
Density here concerns only the image under the empty coefficient.
We use the correction formula at the left endpoint with m = 0, so all
terms representing changes of variables disappear. -/

@[expose] public section
noncomputable section
namespace ScottishThirty.Annulus
open Correction Graph Radii UniformSpace

variable {F : Type} [Field F] (p : ℕ) [CharP F p]

theorem grouped_lift (z : Residue F) (hz : Grouped p z) :
    c a b z ∈ (scalar (tests F)).range := by
  obtain ⟨w, E, f, _, rfl⟩ := hz
  have hH (i : ℕ) (h : s i < a) : s i * (0 : ℕ) < ((0 : ℤ) : ℝ) :=
    False.elim ((a_lt_s i).not_gt h)
  let y := corrected a_le_b ((a_lt_s 0).trans (s_lt_b 0))
    (fun _ ↦ 0) (fun _ ↦ 0) hH p w E f 0 0 (fun _ ↦ le_rfl)
  have hy : y.val ∈ Interval.ring (tests F) ∅ := by rw [← global_piece]; exact y.property
  refine ⟨(Interval.globalEquiv (tests F)).symm ⟨_, hy⟩, ?_⟩
  change Ambient.coeff y.val ∅ = _
  have hp (i : ℕ) :
      (liftPair F a b a (fun _ ↦ 0) (fun _ ↦ 0) 0 f i).1 =
        c a b ((f i).eval (letterVar F i)) := by
    simp [liftPair, factor, change, (a_lt_s i).not_gt, Word.eval, map_list_prod, List.map_map]
  simp [y, corrected_coeff, mixed, liftPower, power, hp, map_prod]

include p in
theorem scalar_dense [NeZero p] [PerfectRing F p] :
    DenseRange (scalar (tests F)) := by
  have h (z : Residue F) : c a b z ∈ (scalar (tests F)).range := by
    obtain ⟨n, v, hv, he⟩ := expanded p z
    rw [← he, map_sum]
    exact Subring.sum_mem _ fun i _ ↦ grouped_lift p _ (hv i)
  have hpoly (y : Poly (Residue F) a b) : (↑y : Base F) ∈ (scalar (tests F)).range := by
    induction y using poly_induction with
    | hz => rw [Completion.coe_zero]; exact Subring.zero_mem _
    | ha y z hy hz => rw [Completion.coe_add]; exact Subring.add_mem _ hy hz
    | hm j x =>
      change term j x ∈ (scalar (tests F)).range
      rw [term_const]
      exact Subring.mul_mem _ ⟨pure _ (fun i ↦ test_const i j), rfl⟩ (h x)
  intro y
  refine closure_mono ?_ (Completion.denseRange_coe y)
  rintro _ ⟨z, rfl⟩
  exact hpoly z

end ScottishThirty.Annulus
end
