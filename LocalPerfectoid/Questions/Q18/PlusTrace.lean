module
public import LocalPerfectoid.Questions.Q18.SmallStage
public import LocalPerfectoid.Questions.Q18.ChangePlus
public import LocalPerfectoid.Questions.Q18.FiniteTest

/-! # Trace and power criteria on the given stages, allowing noninjective maps -/

@[expose] public section
noncomputable section
namespace ScottishEighteen

open ScottishTwentyFive.Eventual.Varying
open TauCeti TauCeti.Huber TauCeti.Perfectoid Topology
variable {A : ℕ → Type} [∀ i, CommRing (A i)] [∀ i, UniformSpace (A i)]
    [∀ i, IsTopologicalRing (A i)] [∀ i, IsTateRing (A i)]
    (S : ∀ i, Pair (A i))
    (σ : ∀ i j : ℕ, i ≤ j → A i →+* A j)
    [DirectedSystem A (σ · · ·)]
    (hc : ∀ i j h, Continuous (σ i j h))
    (hp : ∀ i j h, ∀ a ∈ (S i).plus, σ i j h a ∈ (S j).plus)
    {π : A 0} (hπ : IsPseudoUniformizer π)

variable (p : ℕ) [hpr : Fact p.Prime]

variable [∀ i, IsUniformAddGroup (A i)] [∀ i, CompleteSpace (A i)] [∀ i, T2Space (A i)]

/-- For arbitrary complete Hausdorff Tate pairs the test uses only the
given rings of integral elements. The maps need only be continuous and
preserve these rings. -/
theorem perfectoid_iff_plus_trace :
    IsPerfectoidTateRing p (Limit S σ hc hp hπ) ↔ PlusTraceCriterion p S σ := by
  refine ⟨fun _ ↦ ?_, perfectoid_of_plus_trace S σ hc hp hπ p⟩
  obtain ⟨n, v, hv, hd⟩ := exists_stage_parameter S σ hc hp hπ p
  exact trace_of_level_roots p A S σ hc hp n v hv hd
    (rootsAt_of_perfectoid S σ hc hp hπ p n v hv hd)

theorem perfectoid_iff_powerTest :
    IsPerfectoidTateRing p (Limit S σ hc hp hπ) ↔ PowerTest S σ p :=
  ⟨fun h ↦ powerTest_of_trace S σ hp p ((perfectoid_iff_plus_trace S σ hc hp hπ p).mp h),
    perfectoid_of_powerTest S σ hc hp hπ p⟩

include hc hp in
/-- The trace tests using any compatible plus rings and the maximal
plus rings are equivalent, without comparing the two spectra. -/
theorem plus_trace_iff_trace :
    PlusTraceCriterion p S σ ↔ TraceCriterion p A σ := by
  obtain ⟨w, hw⟩ := IsTateRing.exists_isPseudoUniformizer (A := A 0)
  let T i := Pair.powerBounded (A i)
  have hq : ∀ i j h, ∀ a ∈ (T i).plus, σ i j h a ∈ (T j).plus := by
    simp only [T, Pair.powerBounded_plus]
    exact fun i j h ↦ ScottishTwentyOne.Tilde.plus (hc i j h)
  exact (perfectoid_iff_plus_trace S σ hc hp hw p).symm.trans
    ((change_plus S T σ hc hp hq hw p).trans
      ((perfectoid_iff_plus_trace T σ hc hq hw p).trans
        (plusTraceCriterion_powerBounded p A σ)))

theorem perfectoid_iff_original :
    IsPerfectoidTateRing p (Limit S σ hc hp hπ) ↔ TraceCriterion p A σ :=
  (perfectoid_iff_plus_trace S σ hc hp hπ p).trans (plus_trace_iff_trace S σ hc hp p)

end ScottishEighteen
end
