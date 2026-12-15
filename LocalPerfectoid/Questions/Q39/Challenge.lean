module

public import Mathlib.Algebra.Colimit.Module
public import Mathlib.RingTheory.Finiteness.Defs
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.Stalk.GlobalSections
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.Plus.Sheaf
public import TauCeti.RingTheory.Affinoid.Basic
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Topology.Sheaves.AddCommGrpCat
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic

@[expose] public section
noncomputable section
namespace ScottishBook.Question39

universe u v w

/-- The finite-module part of the refinement criterion. -/
def Statement : Prop :=
  ∀ {R : Type u} [CommRing R] {ι : Type v} [Preorder ι] [DecidableEq ι]
    [IsDirectedOrder ι] [Nonempty ι] {H : ι → Type w} [∀ i, AddCommGroup (H i)]
    [∀ i, Module R (H i)] [∀ i, Module.Finite R (H i)]
    (F : ∀ i j, i ≤ j → H i →ₗ[R] H j) [DirectedSystem H (F · · ·)] (a : R),
    (∀ x : Module.DirectLimit H F, a • x = 0) ↔
      ∀ i, ∃ j, ∃ hij : i ≤ j, ∀ x, a • F i j hij x = 0

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum CategoryTheory TopologicalSpace Opposite

/-- Vanishing on ordinary additive sheaf cohomology in one degree. -/
def Kills {X : Type} [TopologicalSpace X]
    {F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}}
    (φ : F ⟶ F) (i : ℕ) : Prop := ∀ z, Sheaf.H.map φ i z = 0

section
variable {A : Type} [NormedCommRing A] [IsUltrametricDist A] [CompleteSpace A]
  [IsHuberRing A] (S : Pair A) (P : PairOfDefinition A) (hP : P.ringOfDefinition ≤ S.plus)

/-- The scalar map on the original analytic presheaf. -/
def toGlobal : CommRingCat.of A ⟶ (presentationLimitPresheafInCommRingCat P S.plus).obj (op ⊤) :=
  (forget₂ _root_.TopCommRingCat CommRingCat).map
      (eqToHom (CompleteSeparatedTopCommRingCat.of_obj A).symm) ≫
    (TopCommRingCat.isCompleteSeparated.ι ⋙ forget₂ TopCommRingCat CommRingCat).map
      (toPresentationLimit (P := P) S.plus ⊤) ≫
    eqToHom (presentationLimitPresheafInCommRingCat_obj P S.plus (op ⊤)).symm

/-- The additive sheaf of integral sections on the adic spectrum. -/
def integralSheaf (hs : (presentationLimitPresheafInCommRingCat P S.plus).IsSheaf) :
    Sheaf (Opens.grothendieckTopology ↥(spa S.plus)) AddCommGrpCat :=
  ⟨presentationLimitPlusPresheaf S.isRingOfIntegralElements.isPowerBounded_of_mem hP ⋙
    (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat),
    Presheaf.isSheaf_comp_of_isSheaf _ _ _
      (isSheaf_presentationLimitPlusPresheaf_of_isSheaf
        S.isRingOfIntegralElements.isPowerBounded_of_mem hP hs)⟩

/-- Require the action of u on sections to be ordinary multiplication,
as verified in the ambient sheaf on every open. -/
def KilledThrough (j : ℕ) : Prop :=
  ∃ hs : (presentationLimitPresheafInCommRingCat P S.plus).IsSheaf,
    ∀ i : Fin j, ∃ u : S.plus, IsPseudoUniformizer (u : A) ∧
      ∃ φ : integralSheaf S P hP hs ⟶ integralSheaf S P hP hs,
        (∀ (U : Opens ↥(spa S.plus))
          (z : (presentationLimitPlusPresheaf S.isRingOfIntegralElements.isPowerBounded_of_mem
            hP).obj (op U)),
          let ι := (presentationLimitPlusPresheafι
            S.isRingOfIntegralElements.isPowerBounded_of_mem hP).app (op U)
          ι (φ.hom.app (op U) z) =
            (presentationLimitPresheafInCommRingCat P S.plus).map
              (homOfLE (le_top : U ≤ ⊤)).op (toGlobal S P u) * ι z) ∧
        Kills φ (i.val+1)

end

/-- The answer depends only on the abstract commutative ring, with
no continuity or compatibility with a coefficient field required of
the isomorphism. -/
def IntrinsicStatement : Prop :=
  ∃ Φ : ∀ (A : Type) [CommRing A], ℕ → Prop,
    (∀ {A B : Type} [CommRing A] [CommRing B] (_ : A ≃+* B) (j : ℕ), Φ A j ↔ Φ B j) ∧
    ∀ {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
      {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
      [IsHuberRing A], IsAffinoidAlgebra K A → ∀ (S : Pair A) (P : PairOfDefinition A)
      (hP : P.ringOfDefinition ≤ S.plus) (j : ℕ), KilledThrough S P hP j ↔ Φ A j

end ScottishBook.Question39
end
