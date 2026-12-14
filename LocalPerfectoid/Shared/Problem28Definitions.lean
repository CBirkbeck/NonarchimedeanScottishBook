module

public import LocalPerfectoid.Shared.Nonunit
public import LocalPerfectoid.Shared.Kill
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.Rational.Perfect
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Localization.CompletedHomeomorph
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Support
public import Mathlib.RingTheory.Flat.TorsionFree

@[expose] public section
set_option maxHeartbeats 2000000
noncomputable section

namespace LocalPerfectoid.ScottishBook
noncomputable section
open LocalPerfectoid.Sparse TauCeti TauCeti.Huber TauCeti.Perfectoid
open TauCeti.ValuationSpectrum

/-- A joint witness for the perfectoid cases of Problems 28 and 24. -/
def StrictVanishing (p : ℕ) : Prop :=
  ∃ (A : Type) (_r : NormedCommRing A) (_d : IsDomain A) (_ch : CharP A p)
    (_u : IsUltrametricDist A) (_c : CompleteSpace A) (_t : IsTateRing A),
    IsPerfectoidTateRing p A ∧ IsStablyUniform A ∧ IsSheafyRing A ∧
    ∃ (z : A) (T : Finset A) (s : A),
      z ≠ 0 ∧ Isometry (fun a : A ↦ z * a) ∧
      IsClosed (Ideal.span ({z} : Set A) : Set A) ∧
      Ideal.span (T : Set A) = ⊤ ∧ IsUnit s ∧
      (rationalSubset (powerBoundedSubring A) T s).Nonempty ∧
      ∀ P : PairOfDefinition A,
        ∃ h : P.HasDenominatorPower T s (Localization.Away s),
          Nontrivial (ratLoc P T s h) ∧
          IsPerfectoidTateRing p (ratLoc P T s h) ∧
          algebraMap A (ratLoc P T s h) z = 0 ∧
          ¬ Module.Flat A (ratLoc P T s h)



end
end LocalPerfectoid.ScottishBook
end
