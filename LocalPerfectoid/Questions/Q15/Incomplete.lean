module

public import LocalPerfectoid.Questions.Q15.HahnExample
public import LocalPerfectoid.Questions.Q15.DenseTransfer

/-! # Proper dense perfect subfields give incomplete positive examples -/

@[expose] public section
noncomputable section
namespace ScottishFifteen
open TauCeti UniformSpace
open scoped NormedField Valued

def IncompleteExample (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ (K : Type) (_ : NontriviallyNormedField K) (_ : IsUltrametricDist K)
      (_ : CharP K p) (_ : PerfectRing K p) (_ : CharP (Valued.integer K) p)
      (_ : PerfectRing (Valued.integer K) p),
    ¬CompleteSpace K ∧ SphericallyCompleteSpace (Completion K) ∧
    (∀ r : ℝ, 0 < r → ∃ x : K, ‖x‖ = r) ∧ ¬IsField (Valued.integer K) ∧
    IsCoherentRing (WittVector p (Valued.integer K))

theorem incomplete_of_dense (p : ℕ) [Fact p.Prime] {K : Type}
    [NontriviallyNormedField K] [IsUltrametricDist K] [SphericallyCompleteSpace K]
    (hK : ∀ r : ℝ, 0 < r → ∃ x : K, ‖x‖ = r)
    (L : Subfield K) [CharP L p] [PerfectRing L p]
    (hd : Dense (L : Set K)) (hne : L ≠ ⊤) : IncompleteExample p := by
  have hf := full_of_dense L hd hK
  obtain ⟨x, hx⟩ := hf 2 zero_lt_two
  let : NontriviallyNormedField L := { non_trivial := ⟨x, hx.symm ▸ one_lt_two⟩ }
  obtain ⟨hi, hs⟩ := dense_transfer L hd hne
  obtain ⟨hc, hp, hn⟩ := integral_perfect p L
  exact ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, hc, hp,
    hi, hs, hf, hn, witt_integer L hf p⟩

end ScottishFifteen
end
