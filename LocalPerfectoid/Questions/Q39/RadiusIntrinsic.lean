module
public import LocalPerfectoid.Questions.Q39.FieldSupport
public import LocalPerfectoid.Questions.Q39.QuotientRadius
public import LocalPerfectoid.Questions.Q39.RadiusUnit
public import LocalPerfectoid.Questions.Q39.RadiusEquations
public import LocalPerfectoid.Questions.Q39.IntrinsicFinite

/-! # Intrinsic bounded integral cohomology for arbitrary affinoid radii -/

@[expose] public section
noncomputable section
namespace ScottishBook.Question39
open TauCeti TauCeti.Huber ScottishThirtyTwo.Laurent ScottishThirtyNine.Charts
open ScottishThirtyNine.Charts.Intrinsic

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {B : Type} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B] [CompleteSpace B]
    {n : ℕ} (r : Fin n → ℝ) [hr : ∀ i, Fact (0 < r i)]
    (q : Disc K r →ₐ[K] B) (hc : Continuous q) (hs : Function.Surjective q)
    [IsHuberRing B] (X : Pair B) (P : PairOfDefinition B) (hP : P.ringOfDefinition ≤ X.plus)

set_option maxHeartbeats 1000000

include hc hs in
omit [IsHuberRing B] in
private theorem field_components (x : MaximalSpectrum B) :
    ∃ v : MulRingSeminorm (B ⧸ x.asIdeal), (∀ y, y ≠ 0 → v y ≠ 0) ∧
      ∀ y, IsPowerBounded y ↔ v y ≤ 1 := by
  have : IsClosed (x.asIdeal : Set B) := radius_closed r q hc hs _
  obtain ⟨hc',hs'⟩ := quotient_radius r q hc hs x.asIdeal
  exact radius_field r _ hc' hs'
    ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp x.isMaximal)

include hc hs in
private theorem comparisons (j : ℕ) :
    (KilledThrough X P hP j ↔ Criterion B j) ∧
      (KilledThrough X P hP j ↔ FiniteCriterion B j) := by
  have : IsTateRing B := IsTateRing.of_normedAlgebra K B
  have := Affinoid.radius_strong r q hc hs
  have : IsNoetherianRing B := isNoetherianRing_of_isStronglyNoetherian <| by
    rwa [IsUniformAddGroup.rightUniformSpace_eq]
  obtain ⟨e,he,hp⟩ := Affinoid.exists_isolated_powerBounded B
  have hm := projected_model_of_unitBound e he hp (unitBound_components r q hc hs
    (fun g hg hgs hn _ ↦ radius_unitBound_iff r g hg hgs hn))
  choose v hz hv using field_components r q hc hs
  have hkill {π : powerBoundedSubring B} (hπ : IsUnit (π : B))
      {α : Type} [Fintype α] [Nonempty α] {f : α → powerBoundedSubring B}
      (hf : Admissible f π) {k : ℕ} (z : H f k) : e • z = 0 :=
    Isolated.FieldComponent.annihilates v hz hv hπ hf e (fun p h ↦ (hp p h).2) z
  obtain ⟨t,ht⟩ := Change.exists_pseudo (open_projected e he)
  have ho := isRingOfIntegralElements_powerBoundedSubring B
  have hi := (unit_test X P hP (radius_sheaf r q hc hs X P hP)
    ho.isPowerBounded_of_mem ho.isOpen j).trans (model_test_of_vanishing e he hkill j)
  rw [hi]
  refine ⟨⟨fun h ↦ ⟨_,hm,h⟩,?_⟩,?_⟩
  · rintro ⟨R,hR,h⟩
    rwa [hm.unique hR]
  rw [← Change.unitFiniteEquations_iff (open_projected e he) ht]
  exact ⟨fun h ↦ ⟨_,hm,h⟩,by rintro ⟨R,hR,h⟩; rwa [hm.unique hR]⟩

include hc hs in
/-- The same abstract ring test applies at arbitrary positive real radii,
with no restrictions on the kernel of the Banach presentation. -/
theorem radius_intrinsic (j : ℕ) :
    KilledThrough X P hP j ↔ Criterion B j :=
  (comparisons r q hc hs X P hP j).1

include hc hs in
/-- A test by finite families at denominator one inside the unique subring
defined by units in the nonfield minimal components. -/
theorem radius_intrinsic_finite (j : ℕ) :
    KilledThrough X P hP j ↔ FiniteCriterion B j :=
  (comparisons r q hc hs X P hP j).2

end ScottishBook.Question39
end
