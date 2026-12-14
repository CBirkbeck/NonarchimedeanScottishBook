module

public import LocalPerfectoid.Shared.AdicFibreSpace
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Integral
public import TauCeti.RingTheory.Perfectoid.PseudoUniformizerRoots.Existence

@[expose] public section
set_option maxHeartbeats 2000000
noncomputable section

namespace LocalPerfectoid.ScottishBook
noncomputable section
open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum
  TauCeti.AdicSpace LocalPerfectoid.Fibres
variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
  [IsTopologicalRing A] [IsTateRing A] (S : Pair A) (p : ℕ)

/-- One global approximation to each element, at all points of any rank. -/
def SimultaneousPowers (π : A) : Prop :=
  ∀ a : powerBoundedSubring A, ∃ b : powerBoundedSubring A, ∀ x : spa S.plus,
    x.val.valuation ((a : A) - (b : A)^p) ≤ x.val.valuation (π^p)

/-- Approximate the roots themselves inside the completed valued fields. -/
def SimultaneousRoots (π : A) : Prop :=
  ∀ a : powerBoundedSubring A, ∃ b : powerBoundedSubring A, ∀ x : spa S.plus,
    ∀ y : (residueFieldValuation x.val).Completion,
      y ^ p = residueFieldCompletionMap x.val (a : A) →
      Valued.v (y - residueFieldCompletionMap x.val (b : A)) ≤ x.val.valuation π

def PerfectoidResidues : Prop :=
  ∀ x : spa S.plus,
    letI := (isAnalyticPoint_of_isTateRing x.val).isTateRing_residueFieldCompletion
      ((mem_spa_iff _ _).mp x.property).1
    IsPerfectoidTateRing p (residueFieldValuation x.val).Completion

end
end LocalPerfectoid.ScottishBook
end
