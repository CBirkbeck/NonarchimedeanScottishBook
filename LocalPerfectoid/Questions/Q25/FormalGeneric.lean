module

public import LocalPerfectoid.Questions.Q25.FormalFinite

/-! # Computing the bounded generic-field test from polynomial data -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Formal

open Function TauCeti TauCeti.Huber TauCeti.Perfectoid
open scoped NormedField Valued

variable {K A : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    [Nontrivial A] {n : ℕ} (hA : IsAffinoidAlgebra K A) (π : ↥(Disc.Tate (Fin n) K) →ₐ[K] A)
    (hπ : Surjective π) (f : A →ₐ[K] A) (hf : f.Finite)
    (p : ℕ) [hp : Fact p.Prime] [IsPerfectoidField p K]

local notation "T" => Disc.Tate (Fin n) K
local notation "T°" => powerBoundedSubring T
local notation "P" => MvPolynomial (Fin n) 𝓀[K]
local notation "ρ" => Disc.red (I := Fin n) (K := K)
local notation "Φ" => π.powerBoundedMap isAffinoidAlgebra_tate hA
local notation "σ" => f.powerBoundedMap hA hA
local notation "τ" => AlgHom.toRingHom (f.reductionMap hA hA)
local notation "r" => Ideal.Quotient.mk (topologicallyNilpotentIdeal A)
local notation "D" => P ⧸ Ideal.radical (initialIdeal π)
local notation "d" => RingHom.comp (Ideal.Quotient.mk (Ideal.radical (initialIdeal π))) ρ

include hπ in
/-- For every invariant presentation, the bounded generic-field test can
be computed on the polynomial quotient by the radical of the initial ideal.
This comparison does not require nilpotence of the substitution on that radical. -/
theorem generic_iff (t : Fin n → T°)
    (ht : ∀ i, σ (Φ (Disc.coord (K := K) i)) = Φ (t i)) :
    letI : CharP 𝓀[K] p := Disc.residue_char p
    Condition hA f p ↔ polynomialCondition (initialIdeal π)
      (MvPolynomial.aeval (fun i ↦ ρ (t i))) (stable_ideal hA π f t ht) p := by
  have : CharP 𝓀[K] p := Disc.residue_char p
  have : PerfectRing 𝓀[K] p := Disc.residue_perfect p
  have := hA.isNagata_canonicalReduction
  have := Affinoid.reduction_nontrivial hA
  have := Affinoid.reduction_char hA p
  have := Algebra.FiniteType.isNoetherianRing 𝓀[K] D
  obtain ⟨q, hq, hi, he⟩ := image hA π hπ
  have : Nontrivial D := ⟨0, 1, fun h ↦ zero_ne_one (by
    have heq := congrArg q h
    rwa [map_zero, map_one] at heq)⟩
  have H := polynomialCondition_iff (initialIdeal π)
    (MvPolynomial.aeval (fun i ↦ ρ (t i))) (stable_ideal hA π f t ht) p
  refine (condition_iff hA f p).trans ((Iff.trans H ?_).symm)
  refine finite_iff _ _ q hq hi ?_ p
  intro a
  have hd : Surjective (d) := Ideal.Quotient.mk_surjective.comp Disc.red_surj
  obtain ⟨x, rfl⟩ := hd a
  obtain ⟨y, hy, hy'⟩ := iter hA π f t ht 1 x
  rw [pow_one] at hy hy'
  change q (Ideal.Quotient.mk _ (substitution t (ρ x))) = τ (q (d x))
  rw [← hy']
  exact (he y).trans ((congrArg (r) hy.symm).trans
    ((f.reductionMap_mk hA hA _).symm.trans (congrArg τ (he x).symm)))

include hπ hf in
/-- A polynomial criterion using an integral coordinate lift.
Once inverse images of the initial ideal stabilise, check containment
of its radical. If that succeeds, all generic fields in the criterion
come from the polynomial endomorphism on the reduced special fibre. -/
theorem generic_test (t : Fin n → T°)
    (ht : ∀ i, σ (Φ (Disc.coord (K := K) i)) = Φ (t i)) :
    letI : CharP 𝓀[K] p := Disc.residue_char p
    let J := initialIdeal π
    let L := pull (substitution t) J
    (∃ m, L m = L (m + 1)) ∧
    ∀ m, L m = L (m + 1) → J.radical ≤ L m →
      (AffinoidLimit f.toRingHom p ↔ polynomialCondition J
        (MvPolynomial.aeval (fun i ↦ ρ (t i))) (stable_ideal hA π f t ht) p) := by
  have h := stopping hA π hπ f hf p t ht
  exact ⟨h.1, fun m hm hr ↦ ((h.2 m hm).2 hr).trans (generic_iff hA π hπ f p t ht)⟩

end ScottishTwentyFive.Eventual.Formal
end
