module

public import LocalPerfectoid.Questions.Q09.NineCoord
public import LocalPerfectoid.Questions.Q09.NineModule

@[expose] public section

noncomputable section
namespace ScottishNine
open Coord

/-- A module on which every real denominator admits division after killing
torsion, while multiplication by the complex coordinate is injective but
fails to be surjective. -/
theorem Coord.exists_module :
    ∃ (M : Type) (_ : AddCommGroup M) (_ : Module S M),
      Function.Injective (fun m : M ↦ X • m) ∧
      ¬ Function.Surjective (fun m : M ↦ X • m) ∧
      ∀ a : R, ∀ m : M, ∃ k : ℕ, ∃ n : M,
        (algebraMap R S a)^k • (algebraMap R S a • n - m) = 0 := by
  obtain ⟨M, g, m, hi, hs, hdiv⟩ :=
    exists_nine_module X Y prime_X prime_Y X_ndvd_Y XY_max.isPrime
  exact ⟨M, g, m, hi, hs, fun a => hdiv _ (Y_dvd_of_X a)⟩

end ScottishNine
