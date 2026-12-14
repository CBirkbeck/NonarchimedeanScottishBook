module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Action
public import TauCeti.RingTheory.Huber.Pair.Invariant
public import TauCeti.Topology.Algebra.GroupAction.Quotient

/-!
# Problem 12: spectra of invariants are finite orbit quotients

For a finite continuous group action on a Tate ring, restriction of valuations
identifies the orbit space of the spectrum with the spectrum of the fixed ring.
The two targets below cover the adic spectrum `Spa(A,A⁺)` and the continuous
valuation spectrum `Cont(A)`. The homeomorphisms must be the actual restriction
maps, as specified by the formula on every point.

`FixedPoints.subring A G` has carrier `{a | ∀ g, g • a = a}`. The integral
subring downstairs is defined visibly below as the preimage of `A⁺` under the
inclusion of that fixed ring: equivalently `A⁺ ∩ Aᴳ`. `spa` and `cont` are
Tau Ceti's valuation spectra; `MulAction.orbitRel.Quotient` carries the quotient
topology. No assumption on completeness, sheafiness or invertibility of the
group order is made. This challenge imports the group action and quotient-space
infrastructure, not the theorem constructing the spectral quotient homeomorphism.

## The problem as posed

Problem 12 of Kedlaya's *Nonarchimedean Scottish Book*, proposed by David
Hansen, 20 December 2015 (wording lightly edited):

Let `A` be a Tate ring with an action of a finite group `G`. Is the natural map
`Cont(A)/G → Cont(A^G)` always a homeomorphism? Is the corresponding map for
`Spa(A, A⁺)`?

## What was known before

Yes to both, in full generality: Hansen, *Quotients of adic spaces by finite
groups*, announced in a comment of 2016.

These are earlier results and comments, not claims of this file. Sources and
search limits are in `LocalPerfectoid/Questions/README.md`.
-/

@[expose] public section
noncomputable section
universe u v
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum Topology

namespace ScottishBook.Question12

/-- The ring of integral invariant elements: `A⁺ ∩ Aᴳ`, viewed inside `Aᴳ`. -/
def integralInvariants {A : Type u} [CommRing A] (G : Type v) [Group G]
    [MulSemiringAction G A] (Aplus : Subring A) : Subring (FixedPoints.subring A G) :=
  Aplus.comap (FixedPoints.subring A G).subtype

/-- Restriction identifies the adic orbit space with the spectrum of the fixed pair. -/
def AdicSpectrum : Prop :=
  ∀ (A : Type u) [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A]
      (G : Type v) [Group G] [Finite G] [MulSemiringAction G A] [ContinuousConstSMul G A]
      (P : Pair A) [IsInvariantSubring G P.plus],
    ∃ e : MulAction.orbitRel.Quotient G (spa P.plus) ≃ₜ spa (integralInvariants G P.plus),
      ∀ x : spa P.plus, (e (Quotient.mk _ x)).val =
        comap (algebraMap (FixedPoints.subring A G) A) x.val

/-- The same restriction statement for all continuous valuations. -/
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
