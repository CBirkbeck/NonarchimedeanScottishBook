module

public import LocalPerfectoid.Questions.Q25.InitialIdeal
public import LocalPerfectoid.Questions.Q25.IntegralAscent

/-! # A height bound for the special fibre of a presentation -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Formal

open Function TauCeti TauCeti.Huber TauCeti.Perfectoid
open scoped NormedField Valued

theorem finite_height {D E : Type} [CommRing D] [CommRing E] [IsNoetherianRing D]
    (q : D →+* E) (hq : q.Finite) (p : ℕ) [Fact p.Prime] [CharP E p] :
    ∃ e : ℕ, ∀ z : E, ∀ m : ℕ, (∃ x, q x = z ^ (p ^ m)) → ∃ y, q y = z ^ (p ^ e) := by
  let : Algebra D E := q.toAlgebra
  have : Module.Finite D E := hq
  have : IsNoetherian D E := inferInstance
  have : IsNoetherian D (integralClosure D E) :=
    isNoetherian_of_injective (integralClosure D E).val.toLinearMap Subtype.val_injective
  exact Components.uniform_height (D := D) (S := E) p

variable {K A I : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    [Fintype I] (hA : IsAffinoidAlgebra K A) (π : ↥(Disc.Tate I K) →ₐ[K] A)
    (hπ : Surjective π)

local notation "T" => Disc.Tate I K
local notation "T°" => powerBoundedSubring T
local notation "φ" => π.powerBoundedMap isAffinoidAlgebra_tate hA
local notation "r" => Ideal.Quotient.mk (topologicallyNilpotentIdeal A)

include hπ in
/-- Uniformly in z and the exponent, any sufficiently deep p-power
in the image of the integral model has a p-th root in that image.
The integral model need not surject onto the canonical reduction. -/
theorem height [Nontrivial A] (p : ℕ) [Fact p.Prime] [IsPerfectoidField p K] :
    ∃ e : ℕ, ∀ x : T°, ∀ z : CanonicalReduction A, r (φ x) = z ^ (p ^ (e + 1)) →
      ∃ y : T°, r (φ x) = (r (φ y)) ^ p := by
  have := Affinoid.reduction_char hA p
  let hT : IsAffinoidAlgebra K T := isAffinoidAlgebra_tate
  have := hT.isNoetherianRing_canonicalReduction
  let q := (π.reductionMap hT hA).toRingHom
  have hq : q.Finite := π.finite_reductionMap hT hA
    (RingHom.isIntegral_of_surjective _ hπ)
  obtain ⟨e, he⟩ := finite_height q hq p
  refine ⟨e, fun x z hz ↦ ?_⟩
  obtain ⟨y, hy⟩ := he z (e + 1) ⟨_, (π.reductionMap_mk hT hA x).trans hz⟩
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨b, ?_⟩
  have hb : r (φ b) = z ^ (p ^ e) := (π.reductionMap_mk hT hA b).symm.trans hy
  rw [hb, hz, pow_succ, pow_mul]

end ScottishTwentyFive.Eventual.Formal
end
