module

public import LocalPerfectoid.Questions.Q25.GaussRank
public import LocalPerfectoid.Questions.Q25.EqualChar

/-! # The characteristic dichotomy for the bounded affinoid test -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Stable

open TauCeti TauCeti.Huber TauCeti.Perfectoid

variable {K A : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    [Nontrivial A] (hA : IsAffinoidAlgebra K A) (f : A →ₐ[K] A) (hf : f.Finite)
    (p : ℕ) [hp : Fact p.Prime] [IsPerfectoidField p K]

include hf in
theorem of_characteristic_zero
    (H : ∀ [CharZero (CompletedAlgClosure K)], ‖(p : CompletedAlgClosure K)‖ < 1 →
      GaussStable (CompletedAlgClosure K)) :
    AffinoidLimit f.toRingHom p ↔ Condition hA f p := by
  let C := CompletedAlgClosure K
  have hlt : ‖(p : C)‖ < 1 := by
    rw [← map_natCast (algebraMap K C), norm_algebraMap']
    exact IsPerfectoidField.norm_natCast_lt_one p K
  rcases CharP.exists' C with hC | ⟨q, hq, hC⟩
  · exact criterion_of_gauss hA f hf p (H hlt)
  · have hz : (p : C) = 0 := by
      by_contra hne
      have he : (p : C) ^ q = (p : C) := map_natCast (frobenius C q) p
      have he' : ‖(p : C)‖ ^ q = ‖(p : C)‖ ^ (1 : ℕ) := by
        rw [← norm_pow, he, pow_one]
      exact hq.out.ne_one ((pow_right_strictAnti₀ (norm_pos_iff.mpr hne) hlt).injective he')
    have : CharP K p := (CharP.charP_iff_prime_eq_zero hp.out).mpr
      ((algebraMap K C).injective (by rw [map_natCast, hz, map_zero]))
    exact EqualChar.affinoid_iff hA f hf p

end ScottishTwentyFive.Eventual.Stable
end
