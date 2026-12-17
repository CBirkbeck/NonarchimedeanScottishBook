module

public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Basic
public import TauCeti.RingTheory.Huber.Normed
public import TauCeti.RingTheory.Huber.TensorProduct.Completion
public import TauCeti.RingTheory.Perfectoid.Field
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.SheafyRing

/-!
# Problem 32: sheafiness after completed tensor product with an affinoid algebra

Let `K` be a perfectoid field, `A` a complete Hausdorff perfectoid Tate
`K`-algebra, and `B` a complete normed nonarchimedean `K`-algebra admitting the
finite Tate-algebra presentation explicitly defined below. Then the completed
tensor product of `A` and `B` over `K` is sheafy.

`StrictAffinoid` spells out the convention: there are finitely many variables
and a surjective `K`-algebra map from the restricted power series ring at unit
polyradius. Its coefficients tend to zero. This includes singular and
nonreduced quotients; the predicate chooses no quotient norm or presentation.
The additional target `AnyRadius` allows all positive real polyradii and
asks for a continuous surjection, as in the Banach quotient definition.

`CompletedTensor K A B` is the separated completion of `A ⊗[K] B` for the Huber
tensor topology along the displayed adic structure maps. `IsSheafyRing` means
that for every ring of integral elements in its completion, the canonical
structure presheaf on the associated adic spectrum is a sheaf of topological
rings. No choice of a plus ring is suppressed as an extra hypothesis.

## The problem as posed

Problem 32 of Kedlaya's *Nonarchimedean Scottish Book*, proposed by Kiran
Kedlaya, 7 July 2020 (wording lightly edited):

Let `A` be a perfectoid ring over a perfectoid field `K`, and let `B` be an
affinoid algebra over `K`. Is `A ⊗̂_K B` sheafy?

## What was known before

Yes if `B` is seminormal, because `B` is then weakly sousperfectoid in the sense
of Hansen–Kedlaya (<https://kskedlaya.org/papers/criteria.pdf>) and this passes
to the completed tensor product. In general, completed tensor products of sheafy
rings are not known to be sheafy (Kedlaya's 2017 lecture notes,
<https://swc-math.github.io/aws/2017/2017KedlayaNotes.pdf>, Section 2.4).

These are earlier results and comments, not claims of this file. Sources and
search limits are in `LocalPerfectoid/Questions/README.md`.
-/

@[expose] public section
noncomputable section

open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.Huber.CompletedTensor

namespace ScottishBook.Question32

/-- A quotient of a finite-variable, unit-radius Tate algebra, with the actual
surjective presentation written out instead of an imported affinoid predicate. -/
def StrictAffinoid (K : Type*) [NormedField K] [IsUltrametricDist K]
    (B : Type*) [CommRing B] [Algebra K B] : Prop :=
  ∃ (n : ℕ)
    (π : _root_.MvPowerSeries.IsRestricted.subring (R := K) (fun _ : Fin n ↦ 1) →ₐ[K] B),
      Function.Surjective π

/-- The completed tensor product with every such affinoid coefficient algebra is sheafy. -/
def Statement : Prop :=
  ∀ (K A : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
      [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
      [IsTateRing A] [CompleteSpace A] [T2Space A] [Algebra K A]
      (hA : Continuous (algebraMap K A)) (p : ℕ) [Fact p.Prime] [IsPerfectoidField p K]
      [IsPerfectoidTateRing p A]
      {B : Type} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B]
      [CompleteSpace B] (_hB : StrictAffinoid K B),
    letI := IsAdicHom.of_isTateRing hA
    letI := IsTateRing.of_normedAlgebra K B
    letI := IsAdicHom.of_isTateRing (continuous_algebraMap K B)
    IsSheafyRing (CompletedTensor K A B)

/-- The Banach quotient formulation of Problem 32 with arbitrary real radii. -/
def AnyRadius : Prop :=
  ∀ (K A : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
      [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
      [IsTateRing A] [CompleteSpace A] [T2Space A] [Algebra K A]
      (hA : Continuous (algebraMap K A)) (p : ℕ) [Fact p.Prime] [IsPerfectoidField p K]
      [IsPerfectoidTateRing p A]
      {B : Type} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B]
      [CompleteSpace B] {n : ℕ} (r : Fin n → ℝ) [∀ i, Fact (0 < r i)]
      (π : _root_.MvPowerSeries.IsRestricted.subring (R := K) r →ₐ[K] B)
      (_ : Continuous π) (_ : Function.Surjective π),
    letI := IsAdicHom.of_isTateRing hA
    letI := IsTateRing.of_normedAlgebra K B
    letI := IsAdicHom.of_isTateRing (continuous_algebraMap K B)
    IsSheafyRing (CompletedTensor K A B)

end ScottishBook.Question32
end
