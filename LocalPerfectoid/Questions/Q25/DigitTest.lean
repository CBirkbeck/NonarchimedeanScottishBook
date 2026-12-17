module

public import LocalPerfectoid.Questions.Q25.DigitBound

/-! # A finite system on any strict affinoid, uniform in the self-map -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual

open Function TauCeti TauCeti.Huber TauCeti.Perfectoid
open scoped NormedField Valued

variable {K A I : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    [Fintype I] (hA : IsAffinoidAlgebra K A) (π : ↥(Disc.Tate I K) →ₐ[K] A)
    (hπ : Surjective π) (p : ℕ) [Fact p.Prime] [IsPerfectoidField p K]

local notation "φ" => π.powerBoundedMap isAffinoidAlgebra_tate hA
local notation "ι" => RingHom.comp (φ) (Disc.constant (I := I) (K := K))

include hπ in
/-- For any strict presentation choose a depth and a scalar, independent
of the finite self-map. A single iterate passing the recursive test on the
finitely many coordinate images is necessary and sufficient. The same
iterate then solves the ordinary approximation problem for all integral
elements, including on nonreduced affinoids. -/
theorem finite_coordinate_test :
    ∃ (N : ℕ) (d : 𝒪[K]), ‖(p : K)‖ < ‖(d : K)‖ ∧ ‖(d : K)‖ < 1 ∧
      ∀ f : A →ₐ[K] A, f.Finite →
        let σ := f.powerBoundedMap hA hA
        let test := fun m : ℕ ↦ ∀ i : I, Digits p ((ι) d) (N + 1)
          ((σ ^ m) ((φ) (Disc.coord (K := K) i)))
        (AffinoidLimit f.toRingHom p ↔ ∃ m, test m) ∧
        (∀ m, test m → ∀ x, ∃ y, (ι) d ∣ (σ ^ m) x - y ^ p) := by
  obtain ⟨N, t, d, ht, hd, hd', hp, hb⟩ := Digits.parameters hA π hπ p
  exact ⟨N, d, hp, hd', fun f hf ↦ Digits.criterion hA π f hf p N t d ht hd hd' hp.le hb⟩

include hπ in
/-- For every finite endomorphism the elementwise approximation
criterion implies existence of one common level and one precision. -/
theorem uniform_precision (f : A →ₐ[K] A) (hf : f.Finite) (H : AffinoidLimit f.toRingHom p) :
    ∃ d : 𝒪[K], ‖(p : K)‖ < ‖(d : K)‖ ∧ ‖(d : K)‖ < 1 ∧ ∃ m : ℕ, ∀ x, ∃ y,
      (ι) d ∣ (f.powerBoundedMap hA hA ^ m) x - y ^ p := by
  obtain ⟨N, d, hp, hd, h⟩ := finite_coordinate_test hA π hπ p
  obtain ⟨m, hm⟩ := (h f hf).1.mp H
  exact ⟨d, hp, hd, m, (h f hf).2 m hm⟩

end ScottishTwentyFive.Eventual
end
