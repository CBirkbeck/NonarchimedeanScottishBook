module

public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Affinoid.Complete.Basic
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Adic
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.LocallyTate
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Sheaf
public import TauCeti.RingTheory.Perfectoid.Basic
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import TauCeti.Topology.Sheaves.Cohomology.Instances

/-!
# Problem 26: explicit challenge

Exhibit a quasicompact nonaffinoid perfectoid space with vanishing
positive-degree cohomology for every locally finitely presented analytic
module. The perfectoid atlas and the underlying sheaf constructions are
explicit below. Adic spaces, affinoidness and spectra are TauCeti notions;
`SheafOfModules`, `IsFinitePresentation` and `Sheaf.H` are Mathlib's module-sheaf
and cohomology notions. `Subsingleton` says the cohomology group is zero.
No project construction or cohomological proof is imported.

## The problem as posed

Problem 26 of Kedlaya's *Nonarchimedean Scottish Book*, proposed by Kiran
Kedlaya, 2 January 2017 (wording lightly edited):

By examples of Qing Liu, acyclicity of coherent sheaves does not pick out the
affinoid spaces among quasicompact rigid analytic spaces. Is there a similar
failure for affinoid perfectoid spaces among perfectoid spaces?

## What was known before

Only the rigid analytic case, from Liu's 1988 note
(<https://www.math.u-bordeaux.fr/~qliu/articles/cras.pdf>). Maculan–Poineau
(arXiv:1711.04008) relate his examples to notions of Stein space. We found no
earlier perfectoid example.

These are earlier results and comments, not claims of this file. Sources and
search limits are in `LocalPerfectoid/Questions/README.md`.
-/

@[expose] public section
noncomputable section
set_option maxHeartbeats 2000000
universe u v

open CategoryTheory TopologicalSpace TauCeti TauCeti.Huber TauCeti.Huber.PairOfDefinition TauCeti.Perfectoid TauCeti.ValuationSpectrum

namespace ScottishBook.Question26

/-- A perfectoid affinoid is the adic spectrum of a sheafy Huber pair
whose complete Hausdorff Tate ring is perfectoid. -/
def IsPerfectoidAffinoid (p : ℕ) : ObjectProperty PreAdicSpace.{u} := fun X ↦
  ∃ (A : Type u) (_ : CommRing A) (_ : UniformSpace A) (_ : IsUniformAddGroup A)
    (_ : IsTopologicalRing A) (_ : CompleteSpace A) (_ : T2Space A) (_ : IsTateRing A)
    (_ : IsPerfectoidTateRing p A) (S : Pair A) (_ : IsSheafyForEveryPresentation S.plus)
    (P : PairOfDefinition A) (hP : P.ringOfDefinition ≤ S.plus),
    Nonempty (X ≅ presentationLimitPreAdicSpace P S.plus
      S.isRingOfIntegralElements.isPowerBounded_of_mem hP)

/-- A perfectoid space at a prime is an adic space admitting an open cover
by perfectoid affinoids at that prime. -/
def IsPerfectoidSpace (p : ℕ) (X : PreAdicSpace.{u}) : Prop :=
  p.Prime ∧ X.isAdic ∧ ∀ x : X, ∃ U ∈ X.propOpens (IsPerfectoidAffinoid p), x ∈ U

/-- The ordinary structure sheaf, forgetting the topology on the adic
space's sections while retaining the same commutative rings. -/
def structureSheaf (X : PreAdicSpace.{u}) (hX : X.isAdic) :
    TopCat.Sheaf CommRingCat.{u} X.toTopCat :=
  ⟨X.toRingPresheafedSpace.presheaf, Presheaf.isSheaf_comp_of_isSheaf _ _ _ hX.isSheafy⟩

/-- The ordinary sheaf of analytic rings, forgetting commutativity only
for the input type of Mathlib's category of sheaves of modules. -/
abbrev analyticRing (X : AdicSpace.{u}) : TopCat.Sheaf RingCat.{u} X.obj.toTopCat :=
  (sheafCompose (Opens.grothendieckTopology X.obj.toTopCat)
    (forget₂ CommRingCat.{u} RingCat.{u})).obj (structureSheaf X.obj X.property)

/-- The abelian sheaf underlying a module over the analytic structure sheaf. -/
abbrev abelianSheaf {X : AdicSpace.{u}} (M : SheafOfModules.{u} (analyticRing X)) :
    TopCat.Sheaf AddCommGrpCat.{u} X.obj.toTopCat :=
  (SheafOfModules.toSheaf _).obj M

/-- Problem 26 in a stronger form, asking for acyclicity of every locally
finitely presented module on a quasi-compact perfectoid space that is not
affinoid. -/
def Statement : Prop :=
  ∃ (p : ℕ) (X : AdicSpace.{0}), IsPerfectoidSpace p X.obj ∧
    CompactSpace X.obj ∧ ¬ X.obj.isAffinoid ∧
    ∀ M : SheafOfModules.{0} (analyticRing X), M.IsFinitePresentation →
      ∀ n : ℕ, Subsingleton (Sheaf.H.{0} (abelianSheaf M) (n + 1))

end ScottishBook.Question26
end
