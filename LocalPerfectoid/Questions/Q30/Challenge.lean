module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.Stalk.Basic
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.NormedField
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Comap
public import TauCeti.RingTheory.Huber.Normed
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.SheafyRing
public import TauCeti.RingTheory.Huber.StronglyNoetherian
public import Mathlib.RingTheory.Valuation.RankOne
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Artinian.Defs
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.LinearAlgebra.Dimension.Basic

/-!
# Problem 30: a strongly noetherian Tate domain with a nonnoetherian analytic stalk

`Counterexample` is the unconditional target in each prime characteristic.
The domain has Krull dimension one, and every quotient by a nonzero ideal is Artinian.
The point has rank one and support zero. The nonnoetherian local ring is the
stalk of the structure sheaf itself, for every pair of definition. Its maximal
ideal has nonzero powers of every order, although every element of that ideal
has zero p-th power. The cotangent dimension is exactly countably infinite.

The earlier `Statement` gives the derivation criterion used to detect this
failure. A continuous map to a complete nonarchimedean field determines
the point by pulling back the norm valuation.

## The problem as posed

Problem 30 of Kedlaya's *Nonarchimedean Scottish Book*, proposed by Bogdan
Zavyalov, 6 June 2019 (wording lightly edited):

Let `X = Spa(A, A⁺)` for a complete, strongly noetherian Tate Huber pair. Is the
stalk `𝒪_(X,x)` noetherian for every `x ∈ X`?

## What was known before

Yes for pairs topologically of finite type over a complete rank-one valuation
field, by an argument of Temkin. Gabber's comment of March 2021 extends this,
using Fujiwara–Kato, Theorem II.8.3.6, to `A` with a ring of definition that is
noetherian, or topologically of finite type over a microbial complete valuation
ring.

These are earlier results and comments, not claims of this file. Sources and
search limits are in `LocalPerfectoid/Questions/README.md`.
-/

@[expose] public section
noncomputable section

open TauCeti TauCeti.ValuationSpectrum TauCeti.Huber Filter Topology

namespace ScottishBook.Question30

section Point

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [IsTateRing A] {Ap : Subring A} (hAp : ∀ ⦃a⦄, a ∈ Ap → IsPowerBounded a)

/-- The adic point obtained by composing `ρ` with the norm valuation of `K`. -/
def point (ρ : A →+* K) (hρ : Continuous ρ) : spa Ap :=
  ⟨ValuationSpectrum.comap ρ (normSpaPoint K).val,
    comap_mem_spa hρ (fun _ ha ↦ mem_powerBoundedSubring.mpr
      ((hAp ha).map_of_isTateRing hρ.continuousAt)) (normSpaPoint K).property⟩

end Point

def Counterexample : Prop :=
  ∀ p : ℕ, p.Prime →
    ∃ (A : Type) (_ : NormedCommRing A) (_ : IsUltrametricDist A)
      (_ : CompleteSpace A) (_ : IsTateRing A),
      IsDomain A ∧ ringKrullDim A = 1 ∧
      (∀ I : Ideal A, I ≠ ⊥ → IsArtinianRing (A ⧸ I)) ∧
      CharP A p ∧ IsStronglyNoetherian A ∧ ¬IsUniform A ∧
      IsSheafyRing A ∧ IsSheafyForEveryPresentation (powerBoundedSubring A) ∧
      Nonempty (PairOfDefinition A) ∧
      ∃ x : spa (powerBoundedSubring A), x.val.supp = ⊥ ∧ Nonempty x.val.valuation.RankOne ∧
        ∀ P : PairOfDefinition A,
          let O := presentationLimitPresheafInCommRingCat P (powerBoundedSubring A)
          let S := ↥(O.stalk x)
          O.IsSheaf ∧ ¬IsNoetherianRing S ∧ ∃ _ : IsLocalRing S,
            ringKrullDim S = 0 ∧ (∀ z ∈ IsLocalRing.maximalIdeal S, z ^ p = 0) ∧
            ¬IsNilpotent (IsLocalRing.maximalIdeal S) ∧
            Module.rank (IsLocalRing.ResidueField S) (IsLocalRing.CotangentSpace S) =
              Cardinal.aleph0

def Statement : Prop :=
  ∀ {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
      {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
      [IsTateRing A] {Ap : Subring A} [CompleteSpace K]
      (P : PairOfDefinition A) (hAp : ∀ ⦃a⦄, a ∈ Ap → IsPowerBounded a)
    (ρ : A →+* K) (hρ : Continuous ρ)
    (d : ℕ → A →+ K) (_hc : ∀ i, Continuous (d i))
    (_hd : ∀ i a b, d i (a * b) = ρ a * d i b + ρ b * d i a)
    (u : ℕ → A) (_hu : ∀ i, ‖ρ (u i)‖ ≤ 1)
    (z h : ℕ → ℕ → A) (_hh : ∀ i, Tendsto (h i) atTop (𝓝 0))
    (_hz : ∀ i n, z i (n + 1) - z i n = h i n * (u i) ^ n)
    (_hlim : ∀ i, Tendsto (fun n ↦ ρ (z i n)) atTop (𝓝 0))
    (_hone : ∀ i n, d i (z i n) = 1)
    (_hzero : ∀ i j, i < j → ∀ n, d j (z i n) = 0),
    ¬IsNoetherianRing ((presentationLimitPresheafInCommRingCat P Ap).stalk
      (point hAp ρ hρ))

end ScottishBook.Question30
end
