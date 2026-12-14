module

public import TauCeti.AlgebraicGeometry.AdicSpace.Affinoid.Basic
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Adic
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.RationalSubset.Basic
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.SheafyRing
public import TauCeti.RingTheory.Huber.LocalizationTopology.RatLoc
public import TauCeti.RingTheory.Huber.StableUniform
public import TauCeti.RingTheory.Perfectoid.Basic
public import Mathlib.NumberTheory.Padics.Complex

/-!
# Problem 2: is perfectoidness local?

## The problem as posed

Problem 2 of Kedlaya's *Nonarchimedean Scottish Book*, proposed by Kiran Kedlaya,
17 December 2015 (wording lightly edited):

Let `(A, A⁺)` be a Tate Huber pair such that `Spa(A, A⁺)` is a perfectoid space for
some prime `p`. Is `A` necessarily perfectoid?

The comments on the problem ask for the answer when `A` is also assumed uniform,
stably uniform or sheafy.

## The answer

| Hypothesis on `A`          | characteristic `p`   | mixed characteristic     |
| -------------------------- | -------------------- | ------------------------ |
| uniform                    | no: `UniformCharP`   | no: `UniformMixed`       |
| sheafy, or stably uniform  | yes: `SheafyCharP`   | no: `StablyUniformMixed` |

A stably uniform ring is sheafy, so `SheafyCharP` covers both hypotheses in the second
row. Conversely, `SheafyIffStablyUniform` says that a pair with a finite perfectoid
rational cover is sheafy only if it is stably uniform. With no hypothesis on `A` the
answer is no, and the two uniform examples are already counterexamples.

If `(A, A⁺)` is not sheafy then `Spa(A, A⁺)` is not an adic space, so the hypothesis of
the problem needs an interpretation. In the uniform cases we ask for a finite cover of
`Spa(A, A⁺)` by rational subsets whose completed rational localizations are perfectoid.

## What was known before

* Buzzard–Verberkmoes, *Stably uniform affinoids are sheafy*, Proposition 13: no, if
  nothing is assumed about `A`.
* Buzzard–Verberkmoes, Corollary 10, and Kedlaya–Liu, *Relative p-adic Hodge theory:
  foundations*, Proposition 3.1.16: yes, if `A` is sheafy of characteristic `p`.
* Kedlaya–Liu, *Foundations*, Remark 2.8.11: the equivalence `SheafyIffStablyUniform`.
* Kedlaya–Liu, *Imperfect period rings*, Proposition 3.4.10: yes, if `(A, A⁺)` is sheafy
  and the tilt of `Spa(A, A⁺)` is affinoid perfectoid.
* Kedlaya's comment of 2020: yes, if `Spa(A, A⁺)` is an affinoid subdomain of an
  affinoid perfectoid space.
* Hansen–Kedlaya, *Sheafiness criteria for Huber rings*, Remark 3.19, call the locality
  of the perfectoid property an outstanding open problem.

The positive results in the fourth and fifth items are not stated below. Sources are in
`LocalPerfectoid/Questions/README.md`.

## Notation

`powerBoundedSubring A` is `A°`, `spa A⁺` is `Spa(A, A⁺)`, `rationalSubset A⁺ T s` is the
rational subset `U(T/s)`, and `ratLoc P T s` is the completed rational localization
`A⟨T/s⟩`, formed using the pair of definition `P`. A `Pair A` is a ring of integral
elements `A⁺ ⊆ A`, and `ofPair` is the adic space `Spa(A, A⁺)` of a sheafy pair. These,
and the definitions of uniform, stably uniform, sheafy and perfectoid Tate rings, are
in Tau Ceti.
-/

@[expose] public section
noncomputable section

open CategoryTheory TopologicalSpace
open TauCeti TauCeti.Huber TauCeti.Huber.PairOfDefinition TauCeti.Perfectoid
open TauCeti.ValuationSpectrum TauCeti.AdicSpace

namespace ScottishBook.Question02

/-! ### Perfectoid spaces -/

/-- `X` is affinoid perfectoid: it is isomorphic to `Spa(B, B⁺)` for a sheafy
Huber pair whose ring `B` is a complete Hausdorff Tate ring, perfectoid at `p`. -/
def IsAffinoidPerfectoid (p : ℕ) : ObjectProperty PreAdicSpace.{0} := fun X ↦
  ∃ (B : Type) (_ : CommRing B) (_ : UniformSpace B) (_ : IsUniformAddGroup B)
    (_ : IsTopologicalRing B) (_ : CompleteSpace B) (_ : T2Space B) (_ : IsTateRing B)
    (S : Pair B) (hS : IsSheafyForEveryPresentation S.plus),
    IsPerfectoidTateRing p B ∧ Nonempty (X ≅ (ofPair S hS).obj)

/-- A perfectoid space is an adic space covered by affinoid perfectoid opens. -/
def IsPerfectoidSpace (p : ℕ) (X : AdicSpace.{0}) : Prop :=
  ∀ x : X.obj, ∃ U ∈ X.obj.propOpens (IsAffinoidPerfectoid p), x ∈ U

/-! ### Conditions on a complete Tate ring -/

section Conditions

variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
  [IsTopologicalRing A] [IsTateRing A]

/-- The pair `(A, A⁺)` is sheafy and `Spa(A, A⁺)` is a perfectoid space. This is
the hypothesis of Problem 2. -/
def SpaIsPerfectoid (p : ℕ) (S : Pair A) : Prop :=
  ∃ hS : IsSheafyForEveryPresentation S.plus, IsPerfectoidSpace p (ofPair S hS)

/-- `Spa(A, A⁺)` has a finite cover by rational subsets `U(Tᵢ/sᵢ)` for which every
completed rational localization `A⟨Tᵢ/sᵢ⟩` is perfectoid. This makes sense when
`A` is not sheafy. -/
def HasPerfectoidRationalCover (p : ℕ) (Aplus : Subring A) : Prop :=
  ∃ (n : ℕ) (T : Fin n → Finset A) (s : Fin n → A),
    (∀ i, Ideal.span (T i : Set A) = ⊤) ∧
    (∀ (P : PairOfDefinition A) (i : Fin n),
      ∃ h : P.HasDenominatorPower (T i) (s i) (Localization.Away (s i)),
        IsPerfectoidTateRing p (ratLoc P (T i) (s i) h)) ∧
    spa Aplus = ⋃ i, rationalSubset Aplus (T i) (s i)

/-- The pair `(A, A°)`. -/
def powerBoundedPair (A : Type) [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] : Pair A :=
  ⟨powerBoundedSubring A, isRingOfIntegralElements_powerBoundedSubring A⟩

end Conditions

/-! ### The cases -/

/-- **Sheafy, characteristic `p`: yes.** Let `(A, A⁺)` be a complete Tate Huber pair of
characteristic `p`. If `Spa(A, A⁺)` is a perfectoid space, then `A` is perfectoid. -/
def SheafyCharP : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A] [CharP A p]
    (S : Pair A), SpaIsPerfectoid p S → IsPerfectoidTateRing p A

/-- **Stably uniform, mixed characteristic: no.** For every prime `p` there is a complete
stably uniform Tate domain `A` over `ℂ_p` such that `Spa(A, A°)` is a nonempty perfectoid
space, but `A` is not perfectoid. -/
def StablyUniformMixed : Prop :=
  ∀ (p : ℕ) [Fact p.Prime],
    ∃ (A : Type) (_ : NormedCommRing A) (_ : IsDomain A) (_ : IsUltrametricDist A)
      (_ : CompleteSpace A) (_ : IsTateRing A) (σ : ℂ_[p] →+* A),
      Isometry σ ∧ IsStablyUniform A ∧ IsSheafyRing A ∧
      (spa (powerBoundedSubring A)).Nonempty ∧
      SpaIsPerfectoid p (powerBoundedPair A) ∧
      ¬ ∃ q : ℕ, q.Prime ∧ IsPerfectoidTateRing q A

/-- **Uniform, characteristic `p`: no.** For every prime `p` there is a complete uniform
Tate domain of characteristic `p` whose adic spectrum is nonempty and has a finite
rational cover with perfectoid completed localizations, but which is not perfectoid.
It is neither sheafy nor stably uniform. -/
def UniformCharP : Prop :=
  ∀ (p : ℕ) [Fact p.Prime],
    ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (_ : CharP A p)
      (_ : UniformSpace A) (_ : IsUniformAddGroup A) (_ : IsTopologicalRing A)
      (_ : IsTateRing A) (_ : CompleteSpace A) (_ : T2Space A),
      IsUniform A ∧ (spa (powerBoundedSubring A)).Nonempty ∧
      HasPerfectoidRationalCover p (powerBoundedSubring A) ∧
      (¬ ∃ q : ℕ, q.Prime ∧ IsPerfectoidTateRing q A) ∧
      ¬ IsSheafyRing A ∧ ¬ IsStablyUniform A

/-- **Uniform, mixed characteristic: no.** The same over `ℂ_p`, for every prime `p`. -/
def UniformMixed : Prop :=
  ∀ (p : ℕ) [Fact p.Prime],
    ∃ (A : Type) (_ : NormedCommRing A) (_ : IsDomain A) (_ : IsUltrametricDist A)
      (_ : CompleteSpace A) (_ : IsTateRing A) (σ : ℂ_[p] →+* A),
      Isometry σ ∧ IsUniform A ∧ (spa (powerBoundedSubring A)).Nonempty ∧
      HasPerfectoidRationalCover p (powerBoundedSubring A) ∧
      (¬ ∃ q : ℕ, q.Prime ∧ IsPerfectoidTateRing q A) ∧
      ¬ IsSheafyRing A ∧ ¬ IsStablyUniform A

/-- **Sheafy and stably uniform are the same hypothesis here.** If `Spa(A, A⁺)` has a
finite rational cover with perfectoid completed localizations, then `(A, A⁺)` is sheafy
if and only if `A` is stably uniform. There is no assumption on the characteristic. -/
def SheafyIffStablyUniform : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A] (S : Pair A),
    HasPerfectoidRationalCover p S.plus →
      (IsSheafyForEveryPresentation S.plus ↔ IsStablyUniform A)

/-- All cases of Problem 2. -/
def Statement : Prop :=
  SheafyCharP ∧ StablyUniformMixed ∧ UniformCharP ∧ UniformMixed ∧ SheafyIffStablyUniform

end ScottishBook.Question02
