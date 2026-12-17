module

public import TauCeti.RingTheory.Affinoid.RationalFraction
public import TauCeti.RingTheory.Huber.StableUniform
import TauCeti.RingTheory.Affinoid.TopologicallyFiniteType
import TauCeti.RingTheory.Huber.LocalizationTopology.Quotient
import TauCeti.RingTheory.Huber.OpenIdeal

/-! # From rational fractions to stable uniformity -/

public section
namespace ScottishTwentySeven
open TauCeti TauCeti.Huber TauCeti.Huber.PairOfDefinition
open _root_.MvPowerSeries TauCeti.MvPowerSeries

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000

variable {K R : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NormedCommRing R] [NormedAlgebra K R] [IsUltrametricDist R] [CompleteSpace R]
  [IsTateRing R]

private theorem uniform_relation (hA : IsAffinoidAlgebra K R) (P : PairOfDefinition R)
    {m : ℕ} {s : R} {f : Fin m → R} (h : Ideal.span (insert s (Set.range f)) = ⊤)
    (hcl : IsClosed (rationalRelationIdeal f s : Set (weightedRestrictedSubring
      (fun _ : Fin m ↦ ({1} : Set R)) isWeightFamily_one_weight)))
    (hu : IsUniform (RationalFraction s f)) :
    IsUniform (_ ⧸ rationalRelationIdeal f s) := by
  let T := insert s (Set.range f)
  have ht : IsOpen (Ideal.span T : Set R) := by rw [show Ideal.span T = ⊤ from h]; exact isOpen_univ
  let hden := P.hasDenominatorPower_of_isOpen_span T s (Localization.Away s) ht
  let := P.locUniformSpace T s (Localization.Away s) hden
  let := P.isUniformAddGroup_locUniformSpace T s (Localization.Away s) hden
  let := P.isTopologicalRing_locUniformSpace T s (Localization.Away s) hden
  let e := rationalQuotientRingEquiv P T s (Localization.Away s) hden f
    (fun i ↦ Set.mem_insert_of_mem _ ⟨i,rfl⟩) (fun _ ↦ Set.mem_insert_iff.mp)
    (by change Ideal.span (insert s (insert s (Set.range f))) = ⊤; rwa [Set.insert_idem]) hcl
  have he : Continuous e := continuous_rationalQuotientRingEquiv ..
  have he' : Continuous e.symm := continuous_rationalQuotientRingEquiv_symm ..
  refine (isUniform_iff_of_ringEquiv e he he').mpr ?_
  exact (isUniform_iff_of_ringEquiv
    (RationalFraction.completionLocEquiv hA P (Localization.Away s) hden h)
    (RationalFraction.continuous_completionLocEquiv ..)
    (RationalFraction.continuous_completionLocEquiv_symm ..)).mp hu

/-- Stable uniformity can be checked on the affinoid rational fraction algebras.
The denominator need not occur among the numerators of a Huber presentation. -/
theorem stable_of_uniform_fraction (hA : IsAffinoidAlgebra K R)
    (hu : ∀ {m : ℕ} {s : R} {f : Fin m → R},
      Ideal.span (insert s (Set.range f)) = ⊤ → IsUniform (RationalFraction s f)) :
    IsStablyUniform R := by
  constructor
  intro P T s hT
  let hden := P.hasDenominatorPower_of_isOpen_span T s (Localization.Away s) hT
  let := P.locUniformSpace T s (Localization.Away s) hden
  let := P.isUniformAddGroup_locUniformSpace T s (Localization.Away s) hden
  let := P.isTopologicalRing_locUniformSpace T s (Localization.Away s) hden
  let f : Fin (Fintype.card T) → R := fun i ↦ ((Fintype.equivFin T).symm i).val
  have ht : ∀ i, f i ∈ (T : Set R) := fun i ↦ ((Fintype.equivFin T).symm i).property
  have hs : ∀ a ∈ (T : Set R), a ∈ Set.range f := by
    intro a ha
    refine ⟨Fintype.equivFin T ⟨a,ha⟩,?_⟩
    simp [f]
  have hspan : Ideal.span (insert s (T : Set R)) = ⊤ :=
    eq_top_mono (Ideal.span_mono (Set.subset_insert s _)) (IsTateRing.eq_top_of_isOpen hT)
  have hcl : IsClosed (rationalRelationIdeal f s : Set (weightedRestrictedSubring
      (fun _ : Fin (Fintype.card T) ↦ ({1} : Set R)) isWeightFamily_one_weight)) := by
    have := hA.isStronglyNoetherian
    exact (rationalRelationIdeal f s).isClosed_weightedRestrictedSubring_one_weight
  have hspan' : Ideal.span (insert s (Set.range f)) = ⊤ :=
    eq_top_mono (Ideal.span_mono (Set.insert_subset_insert fun a ha ↦ hs a ha)) hspan
  let e := rationalQuotientRingEquiv P T s (Localization.Away s) hden f ht
    (fun a ha ↦ Or.inr (hs a ha)) hspan hcl
  have he : Continuous e := continuous_rationalQuotientRingEquiv ..
  have he' : Continuous e.symm := continuous_rationalQuotientRingEquiv_symm ..
  exact (isUniform_iff_of_ringEquiv e he he').mp (uniform_relation hA P hspan' hcl (hu hspan'))

end ScottishTwentySeven
