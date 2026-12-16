module

public import LocalPerfectoid.Questions.Q25.GaussCases
public import LocalPerfectoid.Questions.Q25.GaussKummer
public import LocalPerfectoid.Questions.Q25.SolverStep
public import LocalPerfectoid.Questions.Q25.KummerSolver

/-! # Gauss stability and the bounded affinoid criterion in all characteristics -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Stable

open TauCeti TauCeti.Huber TauCeti.Perfectoid

variable {C : Type} [NontriviallyNormedField C] [IsUltrametricDist C] [CharZero C]
    [IsAlgClosed C] (p : ℕ) [hp : Fact p.Prime]

set_option synthInstance.maxHeartbeats 100000 in
/-- Finite extensions of each unit-radius Gauss fraction field admit
orthonormal bases for the spectral norm. The Gauss field can be incomplete. -/
theorem gauss_stable (hlt : ‖(p:C)‖ < 1) : GaussStable C := by
  apply gauss_of_kummer hlt
  intro n
  let F := GaussComplete C n
  obtain ⟨φ,h₁,h₂,h₃⟩ := gauss_field (C := C) n
  have G : Kummer.Gauss φ := ⟨h₁,h₂,h₃⟩
  have hp' : ‖(p:F)‖ = ‖(p:C)‖ := Kummer.map_prime C F p
  have hpos : 0 < ‖(p:F)‖ := by
    rw [hp']
    exact norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  apply kummerStep_of_solver (F := F) (C := C) (p := p) (gauss_scalar (C := C) n)
  intro E _ _ _ _ _ h
  exact G.solver p hpos (hp'.trans_lt hlt) h

variable {K A : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    [Nontrivial A] (hA : IsAffinoidAlgebra K A) (f : A →ₐ[K] A) (hf : f.Finite)
    [IsPerfectoidField p K]

include hf in
/-- For a finite self-map of any nonzero strict affinoid over a perfectoid
field, the bounded generic-field test on its stabilized canonical reduction
detects the existence of a globally dense perfectoid affinoid tilde-limit. -/
theorem affinoid_iff : AffinoidLimit f.toRingHom p ↔ Condition hA f p := by
  apply of_characteristic_zero hA f hf p
  intro _ h
  exact gauss_stable p h

end ScottishTwentyFive.Eventual.Stable
end
