module

public import LocalPerfectoid.Shared.OtherProblem8
public import TauCeti.RingTheory.Huber.ModuleTopology.Pair

@[expose] public section
/-!
Problem 9, in the generality of Huber pairs.
The comparison below verifies the rational chart formulation of this
question. NineMain proves its negation using complexification.
-/

namespace ScottishBookQuestions
open TauCeti.Huber TauCeti.Huber.PairOfDefinition LocalPerfectoid.IntegralChoice
universe u

/-- Stable uniformity of the source should imply stable uniformity of the
target for every finite étale morphism of Huber pairs. No Tate assumption. -/
def Question9 : Prop :=
  ∀ {A B : Type u}
    [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
    [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B]
    (S : Pair A) (T : Pair B) (f : S.Hom T),
    f.IsFiniteEtale → ∀ (P : PairOfDefinition A) (Q : PairOfDefinition B),
      RationalSectionsUniform P S.plus → RationalSectionsUniform Q T.plus

/-- A presentation of the same property on all completed rational charts. -/
def UniformCharts {A : Type u}
    [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
    (P : PairOfDefinition A) : Prop :=
  ∀ (T : Finset A) (s : A) (ho : IsOpen (Ideal.span (T : Set A) : Set A)),
    IsUniform (P.completionLocObj T s (Localization.Away s)
      (P.hasDenominatorPower_of_isOpen_span T s _ ho))

theorem question9_iff_charts : Question9.{u} ↔
    ∀ {A B : Type u}
      [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
      [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B]
      (S : Pair A) (T : Pair B) (f : S.Hom T),
      f.IsFiniteEtale → ∀ (P : PairOfDefinition A) (Q : PairOfDefinition B),
        UniformCharts P → UniformCharts Q := by
  constructor
  · intro h A B _ _ _ _ _ _ _ _ S T f hf P Q hP
    exact (uniform_iff Q T.isRingOfIntegralElements).mp
      (h S T f hf P Q ((uniform_iff P S.isRingOfIntegralElements).mpr hP))
  · intro h A B _ _ _ _ _ _ _ _ S T f hf P Q hP
    exact (uniform_iff Q T.isRingOfIntegralElements).mpr
      (h S T f hf P Q ((uniform_iff P S.isRingOfIntegralElements).mp hP))


end ScottishBookQuestions
