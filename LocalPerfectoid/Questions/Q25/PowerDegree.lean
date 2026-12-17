module

public import LocalPerfectoid.Questions.Q25.ApproxHeight
public import Mathlib.RingTheory.Algebraic.Integral

/-! # Comparing the dimensions over power subfields across a finite extension -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.EqualChar

open Function TauCeti Module

variable {K L M : Type} [Field K] [Field L] [Field M]

/-- Degree attached to a field homomorphism. This also handles a
nontrivial self-embedding of a field. -/
def degree (φ : K →+* L) : ℕ :=
  letI := φ.toAlgebra
  finrank K L

theorem degree_comp (φ : K →+* L) (ψ : L →+* M) :
    degree φ * degree ψ = degree (ψ.comp φ) := by
  let := φ.toAlgebra
  let := ψ.toAlgebra
  let := (ψ.comp φ).toAlgebra
  have : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  exact finrank_mul_finrank K L M

theorem degree_pos (φ : K →+* L) (hf : φ.Finite) : 0 < degree φ := by
  let := φ.toAlgebra
  have : Module.Finite K L := hf
  exact finrank_pos

variable (p : ℕ) [Fact p.Prime] [CharP K p] [CharP L p] (e : ℕ)

theorem degree_power (φ : K →+* L) (hf : φ.Finite) :
    degree (iterateFrobenius K p e) = degree (iterateFrobenius L p e) := by
  have he : φ.comp (iterateFrobenius K p e) = (iterateFrobenius L p e).comp φ :=
    RingHom.ext fun x ↦ map_pow φ x _
  apply Nat.eq_of_mul_eq_mul_right (degree_pos φ hf)
  rw [degree_comp, he, ← degree_comp, mul_comm]

section Fraction

attribute [local instance] FractionRing.liftAlgebra

variable {R S : Type} [CommRing R] [CommRing S] [IsDomain R] [IsDomain S]
    (φ : R →+* S) (hi : Injective φ) (hf : φ.Finite)

include hf hi in
/-- Extend a finite injective homomorphism of domains to the generic fields. -/
theorem finite_field :
    ∃ ψ : FractionRing R →+* FractionRing S, ψ.Finite := by
  let := φ.toAlgebra
  have : Module.Finite R S := hf
  have : Module.IsTorsionFree R S :=
    .of_smul_eq_zero fun r x hx ↦ or_iff_not_imp_left.mpr fun hr ↦
      (mul_eq_zero.mp (show φ r * x = 0 from hx)).resolve_left
        (fun he ↦ hr (hi (he.trans (map_zero φ).symm)))
  refine ⟨algebraMap (FractionRing R) (FractionRing S), ?_⟩
  exact (inferInstance : FiniteDimensional (FractionRing R) (FractionRing S))

include hf hi in
theorem degree_fraction [CharP (FractionRing R) p] [CharP (FractionRing S) p] :
    degree (iterateFrobenius (FractionRing R) p e) =
      degree (iterateFrobenius (FractionRing S) p e) := by
  obtain ⟨g, hg⟩ := finite_field φ hi hf
  exact degree_power p e g hg

end Fraction
end ScottishTwentyFive.Eventual.EqualChar
end
