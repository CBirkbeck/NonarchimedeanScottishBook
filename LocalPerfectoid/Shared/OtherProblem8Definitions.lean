module

public import LocalPerfectoid.Shared.OtherStandard
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Adic
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.Localization
public import TauCeti.RingTheory.Huber.StableUniform
public import TauCeti.RingTheory.Huber.RingOfDefinition

@[expose] public section
set_option maxHeartbeats 2000000
noncomputable section

namespace LocalPerfectoid.IntegralChoice
noncomputable section
open CategoryTheory TopologicalSpace TauCeti.Huber TauCeti.Huber.PairOfDefinition
  TauCeti.ValuationSpectrum Opposite
universe v
variable {A : Type v} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [IsHuberRing A] {D B : Subring A}

/-- Stable uniformity read directly on the rational sections of the
presheaf of this particular pair. -/
def RationalSectionsUniform (P : PairOfDefinition A) (B : Subring A) : Prop :=
  ∀ W ∈ spaRationalOpens B, IsUniform ((presentationLimitPresheaf P B).obj (op W))

end
end LocalPerfectoid.IntegralChoice
end
