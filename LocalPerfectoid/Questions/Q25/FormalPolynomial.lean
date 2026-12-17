module

public import LocalPerfectoid.Questions.Q25.FormalSubst
public import LocalPerfectoid.Questions.Q25.FormalTest
public import LocalPerfectoid.Questions.Q25.RegularModel

/-! # Bounded tests from a coordinate lift and polynomial equations -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Formal

open Function TauCeti TauCeti.Huber TauCeti.Perfectoid RingTheory.Sequence
open scoped NormedField Valued

variable {K A : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    [Nontrivial A] {n : ℕ} (hA : IsAffinoidAlgebra K A) (π : ↥(Disc.Tate (Fin n) K) →ₐ[K] A)
    (hπ : Surjective π) (f : A →ₐ[K] A) (hf : f.Finite)
    (p : ℕ) [Fact p.Prime] [IsPerfectoidField p K] (k : ℕ) (hk : 0 < k)

local notation "T" => Disc.Tate (Fin n) K
local notation "T°" => powerBoundedSubring T
local notation "P" => MvPolynomial (Fin n) 𝓀[K]
local notation "ρ" => Disc.red (I := Fin n) (K := K)

include hπ hf hk in
/-- The initial ideal need not be radical. The coordinate substitution
only has to send its radical into the ideal. -/
theorem polynomial_test (t : Fin n → powerBoundedSubring (Disc.Tate (Fin n) K))
    (ht : ∀ i, (f ^ k) (π (Disc.coord (K := K) i)) = π (t i))
    (hr : ∀ a ∈ (initialIdeal π).radical,
      MvPolynomial.aeval (fun i ↦ ρ (t i)) a ∈ initialIdeal π) :
    AffinoidLimit f.toRingHom p ↔ Condition hA f p := by
  apply bounded hA π hπ f hf p hk
  refine (polynomial_iff hA π hπ f k t ?_).mpr hr
  intro i
  apply Subtype.ext
  rw [pb_pow, pow_apply, AlgHom.coe_powerBoundedMap, AlgHom.coe_powerBoundedMap]
  exact ht i

include hπ hf hk in
/-- For a weakly regular reduction of the defining equations, the test
uses just the reductions of those equations and of the coordinate lift. -/
theorem regular_test (t : Fin n → powerBoundedSubring (Disc.Tate (Fin n) K))
    (ht : ∀ i, (f ^ k) (π (Disc.coord (K := K) i)) = π (t i)) (fs : List T°)
    (he : RingHom.ker π.toRingHom = Ideal.ofList (fs.map T°.subtype))
    (hs : IsWeaklyRegular P (fs.map ρ))
    (hr : ∀ a ∈ (Ideal.ofList (fs.map ρ)).radical,
      MvPolynomial.aeval (fun i ↦ ρ (t i)) a ∈ Ideal.ofList (fs.map ρ)) :
    AffinoidLimit f.toRingHom p ↔ Condition hA f p := by
  apply polynomial_test hA π hπ f hf p k hk t ht
  rw [leading_eq, he, leading_of_regular fs hs]
  exact hr

end ScottishTwentyFive.Eventual.Formal
end
