module

public import LocalPerfectoid.Questions.Q25.FormalGeneric

/-! # Positive iterates and polynomial-only generic-field tests -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Formal

open Function TauCeti TauCeti.Huber TauCeti.Perfectoid
open scoped NormedField Valued

variable {K A : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    (hA : IsAffinoidAlgebra K A) (f : A →ₐ[K] A) (hf : f.Finite)
    (p : ℕ) [Fact p.Prime] [IsPerfectoidField p K] (k : ℕ) (hk : 0 < k)

local notation "σ" => f.powerBoundedMap hA hA
local notation "τ" => AlgHom.toRingHom (f.reductionMap hA hA)

omit [IsUltrametricDist K] [CompleteSpace K] [IsUltrametricDist A] [CompleteSpace A] in
include hf in
theorem finite_pow : (f ^ k).Finite := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact AlgHom.Finite.of_surjective _ surjective_id
  | succ k ih =>
    rw [pow_succ']
    exact AlgHom.Finite.comp hf ih

theorem pb_iterate : (f ^ k).powerBoundedMap hA hA = σ ^ k := by
  apply RingHom.ext
  intro x
  exact Subtype.ext (by rw [pb_pow, pow_apply, AlgHom.coe_powerBoundedMap])

include hA hk hf in
/-- Taking a positive power of the self-map preserves the existence of a
perfectoid affinoid limit in both directions. Use a single presentation
test with the same parameters for the two systems. -/
theorem affinoid_iterate :
    AffinoidLimit f.toRingHom p ↔ AffinoidLimit (f ^ k).toRingHom p := by
  obtain ⟨n, π, hπ⟩ := (isAffinoidAlgebra_iff K A).mp hA
  obtain ⟨N, d, hp, hd, h⟩ := finite_coordinate_test hA π hπ p
  let C := (π.powerBoundedMap isAffinoidAlgebra_tate hA).comp (Disc.constant (K := K))
  have hσ : σ (C d) = C d := Subtype.ext (by
    unfold C
    rw [AlgHom.coe_powerBoundedMap, Digits.val, f.commutes])
  rw [(h f hf).1, (h (f ^ k) (finite_pow f hf k)).1, pb_iterate]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, fun i ↦ ?_⟩
    rw [← pow_mul]
    exact Digits.later p _ _ hσ _ (Nat.le_mul_of_pos_left m hk) _ (hm i)
  · rintro ⟨m, hm⟩
    exact ⟨k * m, fun i ↦ by rw [pow_mul]; exact hm i⟩

variable [Nontrivial A]

include hk in
theorem condition_iterate : Condition hA f p ↔ Condition hA (f ^ k) p := by
  have he : ((f ^ k).reductionMap hA hA).toRingHom = τ ^ k := by
    apply RingHom.ext
    intro x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ((f ^ k).reductionMap_mk hA hA y).trans
      (by rw [pb_iterate, reduction_pow])
  rw [condition_iff, condition_iff, he]
  exact Components.iterate_surjective _ p hk

variable {n : ℕ} (π : ↥(Disc.Tate (Fin n) K) →ₐ[K] A) (hπ : Surjective π)
local notation "T°" => powerBoundedSubring (Disc.Tate (Fin n) K)
local notation "ρ" => Disc.red (I := Fin n) (K := K)

include hA hπ hf hk in
/-- For a lift of any positive iterate, both the stopping rule and the
bounded field test use only its polynomial substitution and initial ideal.
The latter can be replaced by a supplied equality with any polynomial ideal. -/
theorem polynomial_only (t : Fin n → T°)
    (ht : ∀ i, (f ^ k) (π (Disc.coord (K := K) i)) = π (t i))
    (J : Ideal (MvPolynomial (Fin n) 𝓀[K])) (he : initialIdeal π = J) :
    letI : CharP 𝓀[K] p := Disc.residue_char p
    let u := MvPolynomial.aeval (fun i ↦ ρ (t i))
    let L := pull u.toRingHom J
    (∃ m, L m = L (m + 1)) ∧
    ∀ m, L m = L (m + 1) → J.radical ≤ L m →
      (AffinoidLimit f.toRingHom p ↔ ∃ hu, polynomialCondition J u hu p) := by
  subst J
  let Φ := π.powerBoundedMap isAffinoidAlgebra_tate hA
  have ht' (i : Fin n) : (f ^ k).powerBoundedMap hA hA (Φ (Disc.coord i)) = Φ (t i) := by
    apply Subtype.ext
    unfold Φ
    rw [AlgHom.coe_powerBoundedMap, AlgHom.coe_powerBoundedMap, AlgHom.coe_powerBoundedMap]
    exact ht i
  have H := generic_test hA π hπ (f ^ k) (finite_pow f hf k) p t ht'
  refine ⟨H.1, fun m hm hr ↦ ?_⟩
  have hx := (affinoid_iterate hA f hf p k hk).trans (H.2 m hm hr)
  exact ⟨fun h ↦ ⟨stable_ideal hA π (f ^ k) t ht', hx.mp h⟩, fun ⟨_, h⟩ ↦ hx.mpr h⟩

end ScottishTwentyFive.Eventual.Formal
end
