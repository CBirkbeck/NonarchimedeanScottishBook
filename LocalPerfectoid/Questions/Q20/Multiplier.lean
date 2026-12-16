module
public import LocalPerfectoid.Questions.Q20.AwayBound
public import LocalPerfectoid.Questions.Q20.GenericEtale
public import LocalPerfectoid.Questions.Q20.Residues

/-! # A nonzero scalar which bounds the integral closure

A finite reduced extension of a reduced perfectoid Tate ring is finite
free with invertible trace discriminant on some nonempty principal open.
Scale the coordinates of the inverse trace matrix and of the generators
simultaneously. The trace of each integral element is integral on this
open. One further factor of the defining scalar, after normalizing it,
lifts integrality and the coordinate identities to the original rings. -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordinary

open Function TauCeti.Huber TauCeti.Perfectoid TensorProduct Polynomial

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000

theorem multiplier_of_perfect_residue {R C : Type}
    [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [IsTateRing R] [Nontrivial R]
    [CommRing C] [Algebra R C] [Module.Finite R C] [IsReduced C]
    (hperf : ∀ (q : Ideal R) [q.IsPrime], PerfectField q.ResidueField)
    (hi : Injective (algebraMap R C)) :
    ∃ s : R, s ≠ 0 ∧ ∃ I : Submodule (powerBoundedSubring R) C, I.FG ∧
      ∀ x : C, IsIntegral (powerBoundedSubring R) x → s • x ∈ I := by
  have : IsReduced R := isReduced_of_injective (algebraMap R C) hi
  obtain ⟨m,b,f,hb,hf⟩ := Purity.integral_generators (A := R) (B := C)
  have hh (i : Fin m) : IsIntegral (powerBoundedSubring R) (b i) := by
    have h := (hf i).2
    rw [aeval_def,eval₂_map] at h
    exact ⟨f i,(hf i).1,h⟩
  obtain ⟨d,hd,n,u,e,he,h⟩ := generic_etale (R := R) hperf b hb
  exact away_bound hd b hb hh u e he h

theorem multiplier (p : ℕ) [Fact p.Prime] {R C : Type}
    [CommRing R] [UniformSpace R] [IsUniformAddGroup R] [IsTopologicalRing R]
    [IsTateRing R] [CompleteSpace R] [T2Space R] [Nontrivial R] [IsPerfectoidTateRing p R]
    [CommRing C] [Algebra R C] [Module.Finite R C] [IsReduced C]
    (hi : Injective (algebraMap R C)) :
    ∃ s : R, s ≠ 0 ∧ ∃ I : Submodule (powerBoundedSubring R) C, I.FG ∧
      ∀ x : C, IsIntegral (powerBoundedSubring R) x → s • x ∈ I :=
  multiplier_of_perfect_residue (Descent.perfect_residue p) hi

end ScottishTwenty.Ordinary
end
