module

public import LocalPerfectoid.Shared.TameField
public import LocalPerfectoid.Shared.TameObstruct

@[expose] public section

/-!
# Separating the parameter from the p-th powers in a completed tame extension

The bound at every finite stage has the same positive lower bound. Passing to the
topological closure therefore preserves the obstruction to being a p-th power.
-/

open IntermediateField

namespace ScottishBookTame

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [IsAlgClosed K]
variable (p : ℕ) [Fact p.Prime] [CharP K p] (H : Subfield K) [IsAlgClosed H]

/-- The quantitative obstruction is preserved under completion of the union of
the prime-to-p stages. -/
theorem tame_obstruction_closure (hH : constants p K ≤ H) (t : K) (ht : 0 < ‖t‖)
    (ht' : ‖t‖ < 1) (d : ℝ) (hd : 0 < d) (hsep : ∀ a ∈ H, d ≤ ‖t - a‖) :
    ∀ b ∈ (tameRatOver p H t).topologicalClosure, d * ‖t‖ ≤ ‖t - b ^ p‖ := by
  have hcl : IsClosed {b : K | d * ‖t‖ ≤ ‖t - b ^ p‖} :=
    isClosed_le continuous_const (continuous_const.sub (continuous_id.pow p)).norm
  refine closure_minimal (s := (tameRatOver p H t : Set K)) ?_ hcl
  intro b hb
  obtain ⟨e, _, he, z, hz, hb⟩ := tameRatOver_stage p H hH (norm_pos_iff.mp ht) hb
  obtain ⟨P, Q, rfl⟩ := (mem_adjoin_simple_iff _ _).mp hb
  exact tame_obstruction p H t ht ht' d hd hsep z e he hz P Q

/-- A closed, algebraically closed subfield missing t can be extended to a field
containing the completed tame field in which t is still no p-th power. -/
theorem exists_obstruction (hc : IsClosed (H : Set K))
    (t : K) (ht : 0 < ‖t‖) (ht' : ‖t‖ < 1) (htH : t ∉ H) :
    ∃ F : Subfield K, H ≤ F ∧ tame p t ≤ F ∧ ∀ b ∈ F, b ^ p ≠ t := by
  have hH := constants_le p H
  have htc : t ∉ closure (H : Set K) := by rwa [hc.closure_eq]
  rw [Metric.mem_closure_iff] at htc
  push Not at htc
  obtain ⟨d, hd, hsep⟩ := htc
  simp only [dist_eq_norm] at hsep
  let F := tameRatOver p H t
  refine ⟨F.topologicalClosure, ?_, ?_, ?_⟩
  · refine le_trans ?_ F.le_topologicalClosure
    intro a ha
    apply Subfield.subset_closure
    exact Or.inl ha
  · exact (tameRat p t).topologicalClosure_minimal
      ((tameRat_le p H hH t).trans F.le_topologicalClosure) F.isClosed_topologicalClosure
  · intro b hb he
    have h := tame_obstruction_closure p H hH t ht ht' d hd hsep b hb
    rw [he, sub_self, norm_zero] at h
    exact not_lt_of_ge h (mul_pos hd ht)

end ScottishBookTame
