module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Integral
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Invariant.Quotient

/-!
# Problem 12: challenge

Restriction of valuations identifies the orbit spaces with the spectra of invariant rings, for both Spa and Cont, with their quotient topologies.

This file states the target without importing this question's solution entry point.
The propositions contain no placeholder proofs.
-/

@[expose] public section
noncomputable section

universe u v
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum Topology

namespace ScottishBook.Question12

def AdicSpectrum : Prop :=
  ∀ (A : Type u) [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A]
      (G : Type v) [Group G] [Finite G] [MulSemiringAction G A] [ContinuousConstSMul G A]
      (P : Pair A) [IsInvariantSubring G P.plus],
    ∃ e : MulAction.orbitRel.Quotient G (spa P.plus) ≃ₜ spa (invariantPair G P).plus,
      ∀ x : spa P.plus, (e (Quotient.mk _ x)).val =
        comap (algebraMap (FixedPoints.subring A G) A) x.val

def ContinuousSpectrum : Prop :=
  ∀ (A : Type u) [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A]
      (G : Type v) [Group G] [Finite G] [MulSemiringAction G A] [ContinuousConstSMul G A],
    ∃ (_act : MulAction G ↥(cont A)), (∀ (g : G) (x : cont A), (g • x).val = g • x.val) ∧
      ContinuousConstSMul G ↥(cont A) ∧
      ∃ e : MulAction.orbitRel.Quotient G (cont A) ≃ₜ cont (FixedPoints.subring A G),
        ∀ x : cont A, (e (Quotient.mk _ x)).val =
          comap (algebraMap (FixedPoints.subring A G) A) x.val

end ScottishBook.Question12
end
