module

public import TauCeti.RingTheory.Huber.LocalizationTopology.Away
public import TauCeti.RingTheory.Huber.Completion.Basic
public import TauCeti.RingTheory.Perfectoid.PerfectRing
public import Mathlib.RingTheory.Localization.Integral

/-!
# Problem 20 in all characteristics

Let `A` be a complete Hausdorff perfectoid Tate ring of characteristic `p`, let
`C` be a finite `A`-algebra, and let `B` be any integral `C`-algebra satisfying
Swan's condition: whenever `x³ = y²`, some `z` satisfies `z² = x` and `z³ = y`.
No finiteness or subintegrality of `B` is required.

The topology on `B` is part of the question, so it is constructed below. Its
ring of definition `plus A B` is the integral closure in `B` of the power-bounded
subring `A°`. For any pseudo-uniformizer `w` in `A°`, the image of `w` defines
neighborhoods of zero by its powers times `plus A B`. The setup lemma `localize`
checks that inverting this image recovers `B`; it does not prove uniformity or
perfectoidness. `PerfectoidCompletion` then states both uniformity of this
specified topology and perfectoidness of its separated completion.

The second target allows mixed characteristic and requires split equations for
each element of the specified ring of definition. The final target drops both
the characteristic restriction and the splitting hypothesis.

## The problem as posed

Problem 20 of Kedlaya's *Nonarchimedean Scottish Book*, proposed by Kiran
Kedlaya, 27 April 2016 (wording lightly edited):

Let `A` be a perfectoid ring, and let `B` be the seminormalization, in the sense
of Swan, of a finite `A`-algebra. Is the completion of `B`, or failing that its
uniform completion, perfectoid?

## What was known before

The list records no answer. Ishizuka–Navarro Chafloque (arXiv:2606.12229) study
the closely related perfectoidizations of finite algebras over a perfectoid
ring.

These are earlier results and comments, not claims of this file. Sources and
search limits are in `LocalPerfectoid/Questions/README.md`.
-/

@[expose] public section
noncomputable section

namespace ScottishBook.Question20

open TauCeti.Huber TauCeti.Perfectoid UniformSpace Topology
open scoped nonZeroDivisors

variable {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    [IsTateRing A] (B : Type) [CommRing B] [Algebra A B]

/-- The prescribed ring of definition: the integral closure of `A°` in `B`. -/
abbrev plus (A : Type) [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    [IsTateRing A] (B : Type) [CommRing B] [Algebra A B] :=
  integralClosure (powerBoundedSubring A) B

/-- The chosen pseudo-uniformizer viewed in that integral closure. -/
abbrev parameter (w : powerBoundedSubring A) : plus A B :=
  algebraMap (powerBoundedSubring A) (plus A B) w

variable [Algebra.IsIntegral A B] (w : powerBoundedSubring A)

/-- Setup for the topology: `B` is this integral closure with the parameter inverted. -/
theorem localize (hw : IsPseudoUniformizer (w : A)) :
    IsLocalization.Away (parameter B w) B := by
  have : IsLocalization.Away w A :=
    (powerBoundedSubring A).isLocalizationAway_of_isOpen (isOpen_powerBoundedSubring A)
      w hw.isTopologicallyNilpotent hw.isUnit
  refine IsLocalization.Away.mk _ (hw.isUnit.map (algebraMap A B)) ?_ ?_
  · intro b
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := (Algebra.IsIntegral.isIntegral (R := A) b
      ).exists_multiple_integral_of_isLocalization (Submonoid.powers w) b
    rw [Submonoid.smul_def, Algebra.smul_def, map_pow] at hn
    refine ⟨n, ⟨_, hn⟩, ?_⟩
    exact mul_comm _ _
  · intro a b h
    exact ⟨0, congrArg (_ * ·) (Subtype.ext h)⟩

/-- Uniformity and perfectoidness for the explicitly specified localization topology. -/
def PerfectoidCompletion (p : ℕ) [Fact p.Prime] (hw : IsPseudoUniformizer (w : A)) : Prop :=
  letI := localize B w hw
  letI : UniformSpace B := awayUniformSpace (parameter B w) B
  letI : IsUniformAddGroup B := isUniformAddGroup_awayUniformSpace (π := parameter B w)
  letI : IsTopologicalRing B := isTopologicalRing_awayTopology (π := parameter B w)
  letI : IsTateRing B := isTateRing_of_hasBasis (hasBasis_nhds_zero_awayTopology
    (π := parameter B w) (A := B))
  IsUniform B ∧ IsPerfectoidTateRing p (Completion B)

/-- Every integral extension satisfying the displayed Swan condition has the claimed completion. -/
def Statement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime],
    ∀ (A : Type) [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
        [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
        [CharP A p] [IsPerfectoidTateRing p A]
        (C : Type) [CommRing C] [Algebra A C] [Module.Finite A C]
        (B : Type) [CommRing B] [Algebra C B] [Algebra A B] [IsScalarTower A C B]
        [Algebra.IsIntegral C B],
      (∀ x y : B, x ^ 3 = y ^ 2 → ∃ z : B, z ^ 2 = x ∧ z ^ 3 = y) →
      ∀ (w : powerBoundedSubring A) (hw : IsPseudoUniformizer (w : A)),
        letI : Algebra.IsIntegral A B := Algebra.IsIntegral.trans C
        PerfectoidCompletion B w p hw

/-- In all characteristics, allow a separate split equation for each bounded element. -/
def SplitStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime],
    ∀ (A : Type) [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
        [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
        [IsPerfectoidTateRing p A]
        (B : Type) [CommRing B] [Algebra A B] [Algebra.IsIntegral A B],
      (∀ x y : B, x ^ 3 = y ^ 2 → ∃ z : B, z ^ 2 = x ∧ z ^ 3 = y) →
      (∀ b : plus A B, ∃ (n : ℕ) (x : Fin n → powerBoundedSubring A),
        (∏ i, (b.val - algebraMap A B (x i : A))) = 0) →
      ∀ (w : powerBoundedSubring A) (hw : IsPseudoUniformizer (w : A)),
        PerfectoidCompletion B w p hw

/-- In all characteristics, every integral Swan-seminormal algebra has perfectoid uniform
completion. -/
def GeneralStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime],
    ∀ (A : Type) [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
        [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
        [IsPerfectoidTateRing p A]
        (B : Type) [CommRing B] [Algebra A B] [Algebra.IsIntegral A B],
      (∀ x y : B, x ^ 3 = y ^ 2 → ∃ z : B, z ^ 2 = x ∧ z ^ 3 = y) →
      ∀ (w : powerBoundedSubring A) (hw : IsPseudoUniformizer (w : A)),
        PerfectoidCompletion B w p hw

end ScottishBook.Question20
end
