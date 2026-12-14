module

public import LocalPerfectoid.Shared.MixedSpace
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Adic

/-!
# The two-open geometric statement for Question 2

Use the actual adic space of the power-bounded pair. Its restrictions
are identified in the category of pre-adic spaces with affinoid models
having nonzero perfectoid rings and the completed integral subrings.
-/

@[expose] public section
namespace ScottishBook.Question02
open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum
open LocalPerfectoid.ScottishBook TopologicalSpace Filter Topology

variable {p : ℕ} [Fact p.Prime]

/-- A sheafy witness over the specified field. In particular the ring is
not perfectoid at *any* prime. The chart statement is required for
every pair of definition. -/
def SheafyCounterexampleOver (p : ℕ) [Fact p.Prime]
    (K : Type) [NontriviallyNormedField K] : Prop :=
  ∃ (A : Type) (_ : NormedCommRing A) (_ : IsDomain A) (_ : CharZero A)
    (_ : IsUltrametricDist A) (_ : CompleteSpace A) (_ : IsTateRing A)
    (σ : K →+* A), Isometry σ ∧ IsPseudoUniformizer (p:A) ∧
    IsUniform A ∧ IsStablyUniform A ∧ IsSheafyRing A ∧
    IsSheafyForEveryPresentation (powerBoundedSubring A) ∧
    (¬ ∃ q : ℕ, q.Prime ∧ IsPerfectoidTateRing q A) ∧
    (spa (powerBoundedSubring A)).Nonempty ∧
    ∀ P : PairOfDefinition A,
      let B := powerBoundedSubring A
      let X := presentationLimitPreAdicSpace P B
        (isRingOfIntegralElements_powerBoundedSubring A).isPowerBounded_of_mem
        P.le_powerBoundedSubring
      PreAdicSpace.isAdic X ∧
      ∃ U : Bool → Opens ↥(spa B),
        (⨆ i, U i) = ⊤ ∧ (∀ i, U i ∈ spaRationalOpens B) ∧
        ∀ i, (U i : Set ↥(spa B)).Nonempty →
          HasMixedModel p σ (X.restrict (Opens.isOpenEmbedding (X := X.toTopCat) (U i)))

-- As in Shared.MixedCover, two different primes cannot both be small.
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

variable {K A : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CharZero K]
    [NormedCommRing A] [IsDomain A] [CharZero A] [IsUltrametricDist A]
    [CompleteSpace A] [IsTateRing A]

set_option maxHeartbeats 1600000 in
theorem geometric_of_cover (σ : K →+* A) (hσ : Isometry σ) (hp : ‖(p:K)‖ < 1)
    (hpseudo : IsPseudoUniformizer (p:A)) (hu : IsUniform A)
    (hs : IsStablyUniform A) (hn : ¬ IsPerfectoidTateRing p A)
    (T : Bool → Finset A) (d : Bool → A)
    (ht : ∀ i, Ideal.span (T i : Set A) = ⊤)
    (hloc : ∀ (P : PairOfDefinition A) (i : Bool),
      ∃ h : P.HasDenominatorPower (T i) (d i) (Localization.Away (d i)),
        IsPerfectoidTateRing p (ratLoc P (T i) (d i) h))
    (hcov : spa (powerBoundedSubring A) =
      ⋃ i, rationalSubset (powerBoundedSubring A) (T i) (d i)) :
    SheafyCounterexampleOver p K := by
  have hi := isRingOfIntegralElements_powerBoundedSubring A
  refine ⟨A,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,σ,hσ,hpseudo,hu,hs,isSheafyRing_of_isStablyUniform,
    isSheafyForEveryPresentation_of_isStablyUniform hi,?_,?_,?_⟩
  · rintro ⟨q,hq,h⟩
    have hq' : ‖(q : K)‖ < 1 := by
      apply tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mp
      apply hσ.isEmbedding.isInducing.tendsto_nhds_iff.mpr
      simp only [Function.comp_def,map_pow,map_natCast,map_zero]
      exact IsPerfectoidTateRing.isTopologicallyNilpotent_natCast q
    obtain rfl := unique_small_prime Fact.out hq hp hq'
    exact hn h
  · exact Set.ne_empty_iff_nonempty.mp fun he =>
      (not_subsingleton_iff_nontrivial.mpr (inferInstance : Nontrivial A))
        ((spa_eq_empty_iff_subsingleton _ hi).mp he)
  · intro P
    refine ⟨isAdic_presentationLimitPreAdicSpace P (powerBoundedSubring A)
      hi.isPowerBounded_of_mem P.le_powerBoundedSubring
      (isSheaf_presentationLimitPresheaf_of_isStablyUniform P P.le_powerBoundedSubring
        hi.isPowerBounded_of_mem),
      fun i => spaBasicOpen (powerBoundedSubring A) (T i) (d i), ?_, ?_, ?_⟩
    · apply eq_top_iff.mpr
      intro x _
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (Set.mem_of_mem_of_subset x.property hcov.le)
      exact Opens.mem_iSup.mpr ⟨j,mem_spaBasicOpen.mpr hj⟩
    · intro i
      apply spaBasicOpen_mem_spaRationalOpens
      simp [ht i]
    · rintro i ⟨x,hx⟩
      obtain ⟨h,hf⟩ := hloc P i
      exact mixed_model_of_ratLoc σ hσ.continuous P _ _ (ht i) h hf x hx

end ScottishBook.Question02
end
