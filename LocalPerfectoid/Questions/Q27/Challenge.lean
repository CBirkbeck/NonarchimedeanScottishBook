module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.Stalk.GlobalSections
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.Plus.Sheaf
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.Rational.StableUniform
public import TauCeti.RingTheory.Huber.Normed
public import Mathlib.Analysis.Normed.Algebra.Basic
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Topology.Sheaves.AddCommGrpCat
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic

/-!
# Problem 27: unbounded integral cohomology of a seminormal Tate ring

`Statement` is a negative answer under the seminormality assumption suggested by Gabber. Over
every complete nontrivially valued nonarchimedean field there is a reduced stably uniform Tate
algebra `A`, satisfying Swan's criterion for seminormality, for which no element of `A°`
invertible in `A` kills `H¹(Spa(A, A°), 𝒪⁺)`. Each class is killed by a power of every
pseudo-uniformizer. The ring `A` is not noetherian.

`Unbounded` describes the action of a scalar on cohomology through an endomorphism of `𝒪⁺` which
is multiplication by that scalar on the sections over every open.

## The problem as posed

Problem 27 of Kedlaya's *Nonarchimedean Scottish Book*, proposed by Kiran
Kedlaya, 11 June 2017 (wording lightly edited):

Let `(A, A⁺)` be a Huber pair with `A` Tate. Is `H¹(Spa(A, A⁺), 𝒪⁺)` always annihilated by some
topologically nilpotent unit of `A`?

Gabber (11 September 2017) remarks that the reduced quotient of `A` should be assumed seminormal.

## What was known before

With that assumption the answer is positive for affinoid algebras over a mixed-characteristic
nonarchimedean field, by the comments of Kedlaya and Gabber. For a reduced affinoid algebra which
is not seminormal the torsion is unbounded. Hansen–Kedlaya
(<https://kskedlaya.org/papers/criteria.pdf>), Proposition 6.7 and Example 6.11, treat the cusp.

These are earlier results and comments, not claims of this file. Sources and
search limits are in `LocalPerfectoid/Questions/README.md`.
-/

@[expose] public section
noncomputable section
namespace ScottishBook.Question27

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum CategoryTheory TopologicalSpace Opposite

section
variable {A : Type} [NormedCommRing A] [IsUltrametricDist A] [CompleteSpace A]
  [IsTateRing A] (P : PairOfDefinition A)

local notation "R" => powerBoundedSubring A
local notation "L" => P.le_powerBoundedSubring

omit [CompleteSpace A] [IsTateRing A] in
theorem bounded : ∀ ⦃a : A⦄, a ∈ R → IsPowerBounded a := fun _ ↦ mem_powerBoundedSubring.mp

/-- The scalar map on the original analytic presheaf. -/
def toGlobal : CommRingCat.of A ⟶ (presentationLimitPresheafInCommRingCat P R).obj (op ⊤) :=
  (forget₂ _root_.TopCommRingCat CommRingCat).map
      (eqToHom (CompleteSeparatedTopCommRingCat.of_obj A).symm) ≫
    (TopCommRingCat.isCompleteSeparated.ι ⋙ forget₂ TopCommRingCat CommRingCat).map
      (toPresentationLimit (P := P) R ⊤) ≫
    eqToHom (presentationLimitPresheafInCommRingCat_obj P R (op ⊤)).symm

/-- The additive sheaf of integral sections on the adic spectrum. -/
def integralSheaf (hs : (presentationLimitPresheafInCommRingCat P R).IsSheaf) :
    Sheaf (Opens.grothendieckTopology ↥(spa R)) AddCommGrpCat :=
  ⟨presentationLimitPlusPresheaf bounded L ⋙
    (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat),
    Presheaf.isSheaf_comp_of_isSheaf _ _ _
      (isSheaf_presentationLimitPlusPresheaf_of_isSheaf
        bounded L hs)⟩

/-- Every element of the plus ring invertible in the analytic ring
acts nontrivially on first cohomology. Each class is torsion for every
pseudo-uniformizer. Specify the action on each open. -/
def Unbounded : Prop :=
  ∃ hs : (presentationLimitPresheafInCommRingCat P R).IsSheaf,
    ∀ u : R, IsUnit (u : A) →
      ∃ φ : integralSheaf P hs ⟶ integralSheaf P hs,
        (∀ (U : Opens ↥(spa R)) (z : (presentationLimitPlusPresheaf bounded L).obj (op U)),
          let ι := (presentationLimitPlusPresheafι bounded L).app (op U)
          ι (φ.hom.app (op U) z) =
            (presentationLimitPresheafInCommRingCat P R).map
              (homOfLE (le_top : U ≤ ⊤)).op (toGlobal P u) * ι z) ∧
        (∃ z, Sheaf.H.map φ 1 z ≠ 0) ∧
        (IsPseudoUniformizer (u : A) → ∀ z, ∃ n : ℕ, (Sheaf.H.map φ 1)^[n] z = 0)

end

/-- Gabber's variant of Problem 27, with the maximal plus ring.
The example is reduced and satisfies Swan's seminormality criterion. -/
def Statement : Prop :=
  ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K],
    ∃ (A : Type) (_ : NormedCommRing A) (_ : NormOneClass A) (_ : IsUltrametricDist A)
      (_ : CompleteSpace A) (_ : NormedAlgebra K A) (_ : IsTateRing A),
      IsStablyUniform A ∧ ¬ IsNoetherianRing A ∧ IsReduced A ∧
        (∀ x y : A, x ^ 3 = y ^ 2 → ∃ z : A, z ^ 2 = x ∧ z ^ 3 = y) ∧
        ∀ P : PairOfDefinition A, Unbounded P

end ScottishBook.Question27
end
