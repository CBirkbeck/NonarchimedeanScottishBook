module

public import LocalPerfectoid.Questions.Q26.TwentySixGeometry
public import TauCeti.RingTheory.Perfectoid.RationalLocalization.CharP
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.LocallyTate

@[expose] public section

namespace ScottishTwentySix
open CategoryTheory TopologicalSpace TauCeti TauCeti.Huber TauCeti.ValuationSpectrum
  TauCeti.Huber.PairOfDefinition TauCeti.Perfectoid

universe u
noncomputable section

/-- A perfectoid affinoid is the adic spectrum of a sheafy Huber pair
whose complete Hausdorff Tate ring is perfectoid. -/
def IsPerfectoidAffinoid (p : ℕ) : ObjectProperty PreAdicSpace.{u} := fun X ↦
  ∃ (A : Type u) (_ : CommRing A) (_ : UniformSpace A) (_ : IsUniformAddGroup A)
    (_ : IsTopologicalRing A) (_ : CompleteSpace A) (_ : T2Space A) (_ : IsTateRing A)
    (_ : IsPerfectoidTateRing p A) (S : Pair A) (_ : IsSheafyForEveryPresentation S.plus)
    (P : PairOfDefinition A) (hP : P.ringOfDefinition ≤ S.plus),
    Nonempty (X ≅ model P S hP)

instance (p : ℕ) : (IsPerfectoidAffinoid.{u} p).IsClosedUnderIsomorphisms where
  of_iso e := fun ⟨A, iA, uA, hgA, htA, hcA, h2A, hA, hp, S, hs, P, hP, ⟨e'⟩⟩ ↦
    ⟨A, iA, uA, hgA, htA, hcA, h2A, hA, hp, S, hs, P, hP, ⟨e.symm ≪≫ e'⟩⟩

/-- A perfectoid space at a prime is an adic space admitting an open cover
by perfectoid affinoids at that prime. -/
def IsPerfectoidSpace (p : ℕ) (X : PreAdicSpace.{u}) : Prop :=
  p.Prime ∧ X.isAdic ∧ ∀ x : X, ∃ U ∈ X.propOpens (IsPerfectoidAffinoid p), x ∈ U

theorem isPerfectoidAffinoid_model (p : ℕ) {A : Type u} [CommRing A] [UniformSpace A]
    [IsUniformAddGroup A] [IsTopologicalRing A] [CompleteSpace A] [T2Space A] [IsTateRing A]
    [IsPerfectoidTateRing p A] (P : PairOfDefinition A) (S : Pair A)
    (hP : P.ringOfDefinition ≤ S.plus) (hS : IsSheafyForEveryPresentation S.plus) :
    IsPerfectoidAffinoid p (model P S hP) :=
  ⟨A, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, S, hS, P, hP, ⟨Iso.refl _⟩⟩

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  (d : Data K) (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem Data.perfectoid : IsPerfectoidSpace p d.space := by
  let W : Opens (model d.pod d.S d.pod_le) := d.locus
  refine ⟨Fact.out, d.adic, PreAdicSpace.exists_mem_propOpens_restrict
    (X := model d.pod d.S d.pod_le) W.isOpenEmbedding
    (IsPerfectoidAffinoid p) ?_⟩
  let P := d.pod
  let S := d.S
  have hb := S.isRingOfIntegralElements.isPowerBounded_of_mem
  refine isBasis_propOpens_presentationLimitPreAdicSpace P S.plus hb d.pod_le _ ?_
  intro T s hT
  refine spaBasicOpen_mem_propOpens P S.plus hb d.pod_le (IsPerfectoidAffinoid p) hT ?_
  intro _ _ _
  have hden := hasDenominatorPower_of_isOpen_span P T s (Localization.Away s) hT
  have := P.isTateRing_completion_locTopology_of_isTateRing T s _ hden
  have := P.isPerfectoidTateRing_completion_locTopology T s _ hden (CharP.cast_eq_zero K p)
  refine isPerfectoidAffinoid_model p _ _
    (P.completionLocalization_ringOfDefinition_le_completedPlusPair S.plus hb d.pod_le T s _ hden)
    ?_
  have hh := isSheafyForEveryPresentation_rationalLocalizationPair P S d.pod_le T s _ hden hT
    (Data.sheaf S)
  rw [completedPlusPair_plus]
  rw [rationalLocalizationPair_plus] at hh
  exact hh

end
end ScottishTwentySix
