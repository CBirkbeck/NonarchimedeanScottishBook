module
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.IsSheafFor
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.SheafForEveryPresentation

/-! # Retractions of matching diagrams on adic spectra

A comparison need only be specified for one cover at a time. The projections
are continuous maps of spaces. They need not preserve multiplication.
-/

@[expose] public section
noncomputable section
namespace ScottishThirtyThree
open TopologicalSpace TauCeti TauCeti.Huber TauCeti.ValuationSpectrum

/-- A continuous inclusion admitting a continuous left inverse. -/
structure Split (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] where
  push : X → Y
  pull : Y → X
  cpush : Continuous push
  cpull : Continuous pull
  split : Function.LeftInverse pull push

variable {A C : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [CommRing C] [TopologicalSpace C] [IsTopologicalRing C]
  {Ap : Subring A} {Cp : Subring C}

/-- Sections of the presentation-limit presheaf. -/
abbrev Sections (P : PairOfDefinition A) (W : Opens (spa Ap)) :=
  ↥(presentationLimit (P := P) Ap W)

/-- The restriction between presentation limits. -/
abbrev res (P : PairOfDefinition A) {W U : Opens (spa Ap)} (h : U ≤ W) :
    Sections P W →+* Sections P U := (presentationLimitMap (P := P) h).hom.val

/-- Agreement on a binary intersection. -/
def Agree (P : PairOfDefinition A) {U V : Opens (spa Ap)} (x : Sections P U)
    (y : Sections P V) : Prop :=
  res P (inf_le_left : U ⊓ V ≤ U) x = res P (inf_le_right : U ⊓ V ≤ V) y

variable {ι : Type*} {W : Opens (spa Ap)} {U : ι → Opens (spa Ap)}
  {Z : Opens (spa Cp)} {V : ι → Opens (spa Cp)}

/-- A split comparison over one cover, including compatibility of the forward
maps on overlaps. The two backward maps only have to commute on single restrictions. -/
structure CoverRetract (P : PairOfDefinition A) (Q : PairOfDefinition C)
    (hU : ⨆ i, U i = W) (hV : ⨆ i, V i = Z) where
  main : Split (Sections P W) (Sections Q Z)
  piece : ∀ i, Split (Sections P (U i)) (Sections Q (V i))
  push_res (i) (x : Sections P W) :
    res Q ((le_iSup V i).trans_eq hV) (main.push x) =
      (piece i).push (res P ((le_iSup U i).trans_eq hU) x)
  pull_res (i) (y : Sections Q Z) :
    res P ((le_iSup U i).trans_eq hU) (main.pull y) =
      (piece i).pull (res Q ((le_iSup V i).trans_eq hV) y)
  compat (i j) (x : Sections P (U i)) (y : Sections P (U j)) :
    Agree P x y → Agree Q ((piece i).push x) ((piece j).push y)

end ScottishThirtyThree
end
