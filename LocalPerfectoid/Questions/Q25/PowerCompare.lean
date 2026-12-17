module

public import LocalPerfectoid.Questions.Q25.PowerRelative
public import TauCeti.RingTheory.Affinoid.NoetherNormalization

/-! # A family of power-independent vectors on the special fibre -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.EqualChar

open Function TauCeti TauCeti.Huber TauCeti.Perfectoid

theorem generic_family {B E I : Type} [CommRing B] [CommRing E] [IsDomain B]
    [IsReduced E] [IsNoetherianRing E] [Fintype I]
    (φ : B →+* E) (hφ : φ.Finite) (hr : ∀ {x}, x ≠ 0 → φ x ∈ nonZeroDivisors E)
    (p : ℕ) [hp : Fact p.Prime] [CharP (FractionRing B) p] (e : ℕ)
    (hd : Fintype.card (Option I) ≤ degree (iterateFrobenius (FractionRing B) p e)) :
    ∃ v : Option I → E, v none = 1 ∧
      ∀ z : Option I → E, ∑ i, (z i) ^ (p ^ e) * v i = 0 → ∀ i, z i = 0 := by
  have hf (j : minimalPrimes E) :
      ∃ t : Option I → Generic.L j, t none = 1 ∧
        ∀ y : Option I → Generic.L j, ∑ i, (y i) ^ (p ^ e) * t i = 0 → ∀ i, y i = 0 := by
    have : j.val.IsPrime := j.property.1.1
    obtain ⟨u, hu, huf⟩ := finite_component φ hφ hr j
    obtain ⟨ψ, hψ⟩ := finite_field u hu huf
    have : CharP (Generic.L j) p := charP_of_injective_ringHom ψ.injective p
    exact choose_independent (iterateFrobenius (Generic.L j) p e) none
      (hd.trans_eq (degree_power p e ψ hψ))
  choose t h1 hi using hf
  exact simultaneous (pow_ne_zero e hp.out.ne_zero) t h1 hi

variable {K A : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    [IsDomain A] (hA : IsAffinoidAlgebra K A) (p : ℕ) [hp : Fact p.Prime]
    [CharP K p] [IsPerfectoidField p K] (e : ℕ)

local notation "D" => CanonicalReduction A
local notation "r" => Ideal.Quotient.mk (topologicallyNilpotentIdeal A)

include hA in
theorem comparison [CharP (FractionRing A) p] :
    ∃ (I : Type) (_ : Fintype I),
      degree (iterateFrobenius (FractionRing A) p e) ≤ Fintype.card (Option I) ∧
        ∃ t : Option I → powerBoundedSubring A, t none = 1 ∧
          ∀ z : Option I → D, ∑ i, (z i) ^ (p ^ e) * r (t i) = 0 → ∀ i, z i = 0 := by
  have := (isPerfectoidField_iff_perfectRing (K := K) (p := p)).mp
    (inferInstance : IsPerfectoidField p K)
  obtain ⟨n, g, hi, hf⟩ := hA.exists_finite_injective
  let T := Disc.Tate (Fin n) K
  let C := CanonicalReduction T
  have hT : IsAffinoidAlgebra K T := isAffinoidAlgebra_tate
  have : IsDomain C := tate_domain K n
  have : CharP (FractionRing T) p :=
    charP_of_injective_ringHom (algebraMap K (FractionRing T)).injective p
  have : CharP C p := Affinoid.reduction_char hT p
  have : CharP (FractionRing C) p := charP_of_injective_ringHom (IsFractionRing.injective C _) p
  let d := Fintype.card (Fin n → Fin (p ^ e))
  have hd : 0 < d := by
    have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.out.ne_zero⟩
    exact Fintype.card_pos
  let I := Fin (d - 1)
  have he : Fintype.card (Option I) = d := by rw [Fintype.card_option, Fintype.card_fin]; omega
  refine ⟨I, inferInstance, ?_, ?_⟩
  · rw [he, ← degree_fraction p e g.toRingHom hi hf]
    exact tate_degree K p e n
  · have hf' : g.toRingHom.Finite := hf
    have := hA.isNagata_canonicalReduction
    obtain ⟨v, hv, hind⟩ := generic_family (g.reductionMap hT hA).toRingHom
      (g.finite_reductionMap hT hA hf'.to_isIntegral) (regular_image hA g hi hf)
      p e (he.trans_le (residual_degree K p e n))
    choose a ha using fun i : I ↦ Ideal.Quotient.mk_surjective (v (some i))
    let t (i : Option I) : powerBoundedSubring A := i.elim 1 a
    have ht (i : Option I) : r (t i) = v i := by
      cases i with
      | none => exact (map_one _).trans hv.symm
      | some i => exact ha i
    exact ⟨t, rfl, fun z hz ↦ hind z (by simpa only [ht] using hz)⟩

end ScottishTwentyFive.Eventual.EqualChar
end
