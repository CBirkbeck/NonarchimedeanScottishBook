module

public import LocalPerfectoid.Shared.FibreStable
public import LocalPerfectoid.Shared.AdicFibreResidue
public import LocalPerfectoid.Shared.StableDescent
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Support

@[expose] public section
set_option maxHeartbeats 2000000
noncomputable section

namespace LocalPerfectoid.ScottishBook
noncomputable section
open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum
open LocalPerfectoid.Sparse LocalPerfectoid.Fibres
universe u

/-- Even the scalar law and retraction law alone are impossible over a
perfectoid Tate ring, at any prime. -/
def NoPerfectoidSplitting (R : Type) [CommRing R] : Prop :=
  ∀ (E : Type u) [CommRing E] [UniformSpace E] [IsUniformAddGroup E] [IsTopologicalRing E]
    [IsTateRing E] [CompleteSpace E] [T2Space E] (q : ℕ) [Fact q.Prime] [IsPerfectoidTateRing q E]
    (f : R →+* E) (s : E → R),
    (∀ b, s (f b) = b) → (∀ b y, s (f b * y) = b * s y) → False

/-- No cover by perfectoid completed rational localisations, for any one
presentation and any index set in the base universe. -/
def NoPerfectoidCover (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [IsTateRing R] : Prop :=
  ∀ (P : PairOfDefinition R) (ι : Type) (L : ι → Finset R) (d : ι → R),
    (∀ i, IsOpen (Ideal.span (L i : Set R) : Set R)) →
    (∀ i, ∃ h : P.HasDenominatorPower (L i) (d i) (Localization.Away (d i)),
      IsPerfectoidTateRing p (ratLoc P (L i) (d i) h)) →
    spa (powerBoundedSubring R) ≠ ⋃ i, rationalSubset (powerBoundedSubring R) (L i) (d i)

/-- The full field test and the two failures on the same ring. -/
def StableFieldExample (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ (R : Type) (_ : NormedCommRing R) (_ : IsDomain R) (_ : CharP R p)
    (_ : IsUltrametricDist R) (_ : CompleteSpace R) (_ : IsTateRing R),
    IsStablyUniform R ∧ IsUniform R ∧ IsSheafyRing R ∧
    (spa (powerBoundedSubring R)).Nonempty ∧
    (¬ ∃ q : ℕ, q.Prime ∧ IsPerfectoidTateRing q R) ∧
    NoPerfectoidCover p R ∧ NoPerfectoidSplitting.{u} R ∧
    ∀ (v : Spv R) (hv : v.IsContinuous),
      letI := (isAnalyticPoint_of_isTateRing v).isTateRing_residueFieldCompletion hv
      IsPerfectoidTateRing p (residueFieldValuation v).Completion

end
end LocalPerfectoid.ScottishBook
end
