module
public import LocalPerfectoid.Questions.Q25.PathCover

/-! # Complete analytic affinoid opens and their inverse images -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace

set_option maxHeartbeats 1800000

/-- An affinoid open presented by a complete sheafy Tate pair. -/
structure AffineOpen (X : PreAdicSpace.{0}) where
  B : Type
  [ring : CommRing B]
  [uniform : UniformSpace B]
  [add : IsUniformAddGroup B]
  [top : IsTopologicalRing B]
  [tate : IsTateRing B]
  [complete : CompleteSpace B]
  [t2 : T2Space B]
  S : Pair B
  hS : IsSheafyForEveryPresentation S.plus
  Q : PairOfDefinition B
  hQ : Q.ringOfDefinition ≤ S.plus
  j : aff S Q hQ ⟶ X
  hj : IsOpenImmersion j

variable {X : PreAdicSpace.{0}}

namespace AffineOpen

attribute [instance] ring uniform add top tate complete t2 hj

abbrev A (a : AffineOpen X) : PreAdicSpace.{0} := aff a.S a.Q a.hQ

def U (a : AffineOpen X) : Opens X :=
  ⟨Set.range a.j.base,a.j.isOpenEmbedding.isOpen_range⟩

end AffineOpen

/-- Each affinoid open has affinoid inverse image. -/
def AffinePullback (F : X ⟶ X) : Prop :=
  ∀ a : AffineOpen X, ∃ b : AffineOpen X, Set.range b.j.base = F.base ⁻¹' Set.range a.j.base

end ScottishTwentyFive.Eventual.Rigid
end
