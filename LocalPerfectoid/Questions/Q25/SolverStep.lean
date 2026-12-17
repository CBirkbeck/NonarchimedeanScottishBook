module

public import LocalPerfectoid.Questions.Q25.SylowStep
public import LocalPerfectoid.Questions.Q25.KummerAttain

/-! # Reduction of stability to the projected Kummer equation -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Stable

open Function Module Finset IsUltrametricDist Polynomial IntermediateField
open scoped IntermediateField

variable {C F : Type} [NontriviallyNormedField C] [IsAlgClosed C]
    [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F]
    [NormedAlgebra C F] {p : ℕ} [Fact p.Prime]

theorem kummerStep_of_solver (hs : ∀ x : F, ∃ c : C, ‖c‖ = ‖x‖)
    (H : ∀ (E : Type) [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E]
      [NormedAlgebra F E] [FiniteDimensional F E], UnitBasis F E → Kummer.Solver E p) :
    KummerStep F p := by
  intro E L _ _ _ _ _ _ _ _ _ _ _ _ _ he _ z hz hne hzp
  apply Kummer.witness p (H E he) z hz hne hzp
  intro x
  obtain ⟨a, ha⟩ := scalar_norm hs x
  exact ⟨_, (norm_algebraMap' E (algebraMap C F a)).trans ((norm_algebraMap' F a).trans ha)⟩

theorem orthonormal_of_solver [CharZero C] (hs : ∀ x : F, ∃ c : C, ‖c‖ = ‖x‖)
    (hp : ‖(p : C)‖ < 1)
    (H : ∀ (E : Type) [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E]
      [NormedAlgebra F E] [FiniteDimensional F E], UnitBasis F E → Kummer.Solver E p) :
    Orthonormal F :=
  (kummerStep_of_solver hs H).orthonormal hp hs

end ScottishTwentyFive.Eventual.Stable
end
