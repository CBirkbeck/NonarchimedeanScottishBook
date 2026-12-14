module

public import LocalPerfectoid.Shared.AdicTowerGap
public import LocalPerfectoid.Shared.FibreStableResults
public import LocalPerfectoid.Shared.ScottishBook

@[expose] public section
set_option maxHeartbeats 2000000
noncomputable section

namespace LocalPerfectoid.ScottishBook
noncomputable section
open CategoryTheory TopologicalSpace
open TauCeti TauCeti.Huber TauCeti.Huber.PairOfDefinition TauCeti.Perfectoid TauCeti.ValuationSpectrum
open LocalPerfectoid.Sparse LocalPerfectoid.Fibres
variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
  [IsTopologicalRing A] [IsTateRing A]

/-- The principal open D(t), defined by the support of each valuation. -/
def nonvanishing (t : A) : Set ↥(spa (powerBoundedSubring A)) :=
  {v | t ∉ v.val.supp}

/-- Every point of the principal open has an ambient rational neighbourhood
contained in that open and isomorphic to a nonempty perfectoid affinoid. -/
def PerfectoidOn (p : ℕ) (P : PairOfDefinition A) (t : A) : Prop :=
  let B := powerBoundedSubring A
  let X := presentationLimitPreAdicSpace P B
    (isRingOfIntegralElements_powerBoundedSubring A).isPowerBounded_of_mem
    P.le_powerBoundedSubring
  PreAdicSpace.isPreAdic X ∧
  ∀ v ∈ nonvanishing t, ∃ U ∈ spaRationalOpens B,
    v ∈ U ∧ (U : Set ↥(spa B)) ⊆ nonvanishing t ∧
    HasPerfectoidModel p (X.restrict (Opens.isOpenEmbedding (X := X.toTopCat) U))

/-- A sheafy stably uniform Tate domain with a dense perfectoid principal
open and with no perfectoid structure on the given topological ring. -/
def DensePerfectoidOpen (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ (R : Type) (_ : NormedCommRing R) (_ : IsDomain R) (_ : CharP R p)
    (_ : IsUltrametricDist R) (_ : CompleteSpace R) (_ : IsTateRing R),
    IsStablyUniform R ∧ IsUniform R ∧ IsSheafyRing R ∧
    (spa (powerBoundedSubring R)).Nonempty ∧
    (¬ ∃ q : ℕ, q.Prime ∧ IsPerfectoidTateRing q R) ∧
    ∃ t : R, t ≠ 0 ∧ IsOpen (nonvanishing t) ∧ Dense (nonvanishing t) ∧
      (∃ z : spa (powerBoundedSubring R), (nonvanishing t)ᶜ = {z}) ∧
      ∀ P : PairOfDefinition R, PerfectoidOn p P t

end
end LocalPerfectoid.ScottishBook
end
