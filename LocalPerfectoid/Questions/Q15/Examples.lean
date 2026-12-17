module

public import LocalPerfectoid.Questions.Q15.SmallCounterexample
public import LocalPerfectoid.Questions.Q15.HahnRoot
public import LocalPerfectoid.Questions.Q15.HahnGap
public import LocalPerfectoid.Questions.Q15.Incomplete

/-! # A genuinely incomplete positive example in every characteristic -/

@[expose] public section
namespace LocalPerfectoid.ScottishBook
open ScottishFifteen ScottishFifteen.Hahn

/-- The fraction field of bounded-support Hahn series is perfect and dense.
The series with square exponents witnesses that it is a proper subfield. -/
theorem problem15_incomplete (p : ℕ) [Fact p.Prime] : IncompleteExample p := by
  let k := ZMod p
  have := char_L p k
  have := perfect_L p k
  apply incomplete_of_dense p (K := HahnSeries ℝ k) (all_sizes k) (L k) (dense_L k)
  intro h
  have hz : gap k ∈ L k := by rw [h]; trivial
  obtain ⟨x, hx, hb, hc⟩ := mem_L.mp hz
  exact gap_unbounded x hx hb hc

end LocalPerfectoid.ScottishBook
