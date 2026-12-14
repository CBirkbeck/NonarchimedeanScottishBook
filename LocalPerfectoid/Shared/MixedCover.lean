module

public import LocalPerfectoid.Shared.MixedObstruction
public import LocalPerfectoid.Shared.SpaCover

/-!
# The eight rational opens in mixed characteristic

The correction factor in P + Q = w²u is an integral unit of the sparse
ring itself. Simultaneous multiplication of P, Q and their two pairs of
numerators by its inverse gives the exact identities used by the valuation
cover argument. This file proves the cover and the global obstruction.
Perfectoidness of the completed localisations is a separate question.
-/

@[expose] public section

noncomputable section
namespace LocalPerfectoid.Sparse
open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum

private theorem unique_small_prime {R : Type*} [NormedCommRing R] [NormOneClass R]
    [IsUltrametricDist R] {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hsp : ‖(p:R)‖ < 1) (hsq : ‖(q:R)‖ < 1) : p = q := by
  by_contra h
  obtain ⟨a,b,he⟩ := ((Nat.coprime_primes hp hq).mpr h).isCoprime
  have he' := congrArg (Int.castRingHom R) he
  simp only [map_add, map_mul, map_one, Int.coe_castRingHom, Int.cast_natCast] at he'
  have hlt (z : ℤ) {x : R} (hx : ‖x‖ < 1) : ‖(z:R) * x‖ < 1 :=
    (norm_mul_le _ _).trans_lt <| (mul_le_of_le_one_left (norm_nonneg _)
      (IsUltrametricDist.norm_intCast_le_one _ z)).trans_lt hx
  have hu := (IsUltrametricDist.norm_add_le_max _ _).trans_lt
    (max_lt (hlt a hsp) (hlt b hsq))
  rw [he', norm_one] at hu
  exact hu.false

namespace Coords.MixedModel

variable {F : Type} [NontriviallyNormedField F] {p : ℕ} [Fact p.Prime]
    {A : Coords F p} (M : A.MixedModel)

def unitW : A.ringˣ :=
  ⟨⟨M.w, A.scalar_mem M.mem⟩, ⟨M.w⁻¹, A.scalar_mem (A.K.inv_mem M.mem)⟩,
   Subtype.ext (mul_inv_cancel₀ M.ne), Subtype.ext (inv_mul_cancel₀ M.ne)⟩

theorem nil_unitW : IsTopologicallyNilpotent (M.unitW : A.ring) :=
  tendsto_pow_atTop_nhds_zero_of_norm_lt_one (show ‖(M.unitW : A.ring)‖ < 1 from M.small)

variable [IsUltrametricDist F] [CompleteSpace F]

theorem unit_factor :
    ∃ u : A.ringˣ, A.elP + A.elQ = (M.unitW : A.ring) ^ 2 * (u : A.ring) ∧
      ‖(u : A.ring) - 1‖ < 1 ∧ ‖(u : A.ring)‖ = 1 ∧ ‖(↑(u⁻¹) : A.ring)‖ = 1 := by
  let _ := A.complete
  apply Mixed.close_unit (M.unitW.isUnit.pow 2)
  rw [norm_pow]
  exact M.pq.trans_lt M.large

/-- The unit is taken inside the closed sparse ring, not just its ambient field. -/
def correction : A.ringˣ := M.unit_factor.choose

theorem sum_eq : A.elP + A.elQ = (M.unitW : A.ring)^2 * (M.correction : A.ring) :=
  M.unit_factor.choose_spec.1

theorem norm_correction : ‖(M.correction : A.ring)‖ = 1 :=
  M.unit_factor.choose_spec.2.2.1

theorem norm_correction_inv : ‖(↑(M.correction⁻¹) : A.ring)‖ = 1 :=
  M.unit_factor.choose_spec.2.2.2

/-- Normalising the four coordinate families avoids any choice of roots of
the correction unit. -/
def data : CoverData A.ring where
  P := A.elP * ↑M.correction⁻¹
  Q := A.elQ * ↑M.correction⁻¹
  X s := A.elX s * ↑M.correction⁻¹
  Y s := A.elY s * ↑M.correction⁻¹
  w := M.unitW
  pq := by rw [← add_mul, M.sum_eq, mul_assoc, Units.mul_inv, mul_one]
  xmul := by rw [mul_mul_mul_comm, A.elX_mul, mul_pow, sq (↑M.correction⁻¹ : A.ring)]
  ymul := by rw [mul_mul_mul_comm, A.elY_mul, mul_pow, sq (↑M.correction⁻¹ : A.ring)]

theorem cover :
    spa (powerBoundedSubring A.ring) =
      ⋃ i, rationalSubset (powerBoundedSubring A.ring)
        (M.data.chart i).nums (M.data.chart i).den := by
  apply RationalChart.spa_eq_iUnion
  exact fun _ _ _ v hv => M.data.cover v M.nil_unitW hv

include M in
theorem not_any_prime :
    letI := A.tate M.param
    letI := A.complete
    ¬ ∃ q : ℕ, q.Prime ∧ IsPerfectoidTateRing q A.ring := by
  let _ := A.tate M.param
  let _ := A.complete
  rintro ⟨q,hq,h⟩
  have hq' : ‖(q : A.ring)‖ < 1 :=
    tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mp
      (IsPerfectoidTateRing.isTopologicallyNilpotent_natCast q)
  have he : p = q := unique_small_prime Fact.out hq
    (show ‖(p : A.ring)‖ < 1 from M.small_prime) hq'
  subst q
  exact M.not_perfectoid h

end Coords.MixedModel

/-- The mixed-characteristic global assertions and the canonical rational
cover, for every algebraically closed scalar field with the indicated norm.
This statement makes no local perfectoidness assertion. -/
theorem mixed_sparse_cover (p : ℕ) [Fact p.Prime] (K : Type)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CharZero K] [IsAlgClosed K]
    (hp : ‖(p : K)‖ < 1) :
    ∃ (F : Type) (_ : NontriviallyNormedField F) (_ : IsUltrametricDist F)
      (_ : CompleteSpace F) (_ : CharZero F) (A : Coords F p) (M : A.MixedModel),
      letI := A.tate M.param
      letI := A.complete
      CharZero A.ring ∧ IsDomain A.ring ∧ IsUniform A.ring ∧
      (¬ ∃ q : ℕ, q.Prime ∧ IsPerfectoidTateRing q A.ring) ∧
      (spa (powerBoundedSubring A.ring)).Nonempty ∧
      Fintype.card CoverData.Index = 8 ∧
      spa (powerBoundedSubring A.ring) =
        ⋃ i, rationalSubset (powerBoundedSubring A.ring)
          (M.data.chart i).nums (M.data.chart i).den := by
  obtain ⟨F, nF, uF, cF, hF, A, ⟨M⟩⟩ := exists_mixed_model p K hp
  let _ := A.tate M.param
  let _ := A.complete
  refine ⟨F,nF,uF,cF,hF,A,M,A.ring.subtype.charZero,inferInstance,A.uniform M.param,
    M.not_any_prime, ?_, CoverData.card_index, M.cover⟩
  exact Set.ne_empty_iff_nonempty.mp fun he =>
    (not_subsingleton_iff_nontrivial.mpr (inferInstance : Nontrivial A.ring))
      ((spa_eq_empty_iff_subsingleton _
        (isRingOfIntegralElements_powerBoundedSubring A.ring)).mp he)

end LocalPerfectoid.Sparse
end
