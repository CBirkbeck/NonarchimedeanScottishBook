module
public import LocalPerfectoid.Questions.Q20.UniformApprox
public import LocalPerfectoid.Questions.Q20.TwentyPolynomial

/-! # Closure of radicals, collision approximation, and split Swan extensions -/

@[expose] public section
noncomputable section
namespace ScottishTwenty
open TauCeti TauCeti.Huber TauCeti.Perfectoid Collision

variable (p : ℕ) [hp : Fact p.Prime] {A : Type*} [CommRing A]
    [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A]
    [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A]

theorem perfectoid_approximation (A : Type*) [CommRing A]
    [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A]
    [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A] :
    AlgebraicApproximation p (powerBoundedSubring A) :=
  Fourier.algebraic_approximation p _

include hp in
theorem perfectoid_lattice (A : Type*) [CommRing A]
    [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A]
    [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A] :
    LatticeProperties A :=
  lattice_of_power_approximation (perfectoid_approximation p A)

include p in
/-- Simultaneously impose algebraic collision conditions on an approximate tuple. -/
theorem perfectoid_collisions {ι α : Type*} [Fintype ι]
    (x : ι → α → A) (z : ι → A) (hz : ∀ i j, z i - z j ∈ (equations x i j).radical.closure)
    (U : Set A) (hU : IsOpen U) (h0 : 0 ∈ U) :
    ∃ y : ι → A, (∀ i j, y i - y j ∈ (equations x i j).radical) ∧
      ∀ i, y i - z i ∈ U :=
  perfectoid_root_approximation (perfectoid_approximation p A) x z hz U hU h0

/-- For every ideal, quotienting by the closure of its ordinary radical
gives a perfectoid Tate ring. -/
theorem perfectoid_radical_quotient (I : Ideal A) :
    let J := I.radical.closure
    letI : IsClosed (J : Set A) := isClosed_closure
    letI : UniformSpace (A ⧸ J) := IsTopologicalAddGroup.rightUniformSpace _
    letI : IsUniformAddGroup (A ⧸ J) := isUniformAddGroup_of_addCommGroup
    letI : CompleteSpace (A ⧸ J) := QuotientAddGroup.completeSpace_right A J.toAddSubgroup
    IsPerfectoidTateRing p (A ⧸ J) :=
  perfectoid_closed_radical_quotient (perfectoid_approximation p A) I

namespace Split
variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [IsTateRing A] [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A]

/-- Uniform completion for every Swan-seminormal subalgebra of a finite power. -/
theorem perfectoid_subalgebra {ι : Type} [Fintype ι] (B : Subalgebra A (ι → A))
    (hs : SwanSeminormal B) (w : powerBoundedSubring A) (hw : IsPseudoUniformizer (w : A)) :
    letI : Algebra.IsIntegral A B := Algebra.IsIntegral.of_injective B.val Subtype.val_injective
    PerfectoidCompletion B w p hw :=
  perfectoid_of_approximation p B (perfectoid_approximation p A) hs w hw

/-- Uniform completion for every integral Swan extension admitting a split
monic equation element by element. No common splitting family is needed. -/
theorem perfectoid_split {B : Type} [CommRing B] [Algebra A B] [Algebra.IsIntegral A B]
    (hs : SwanSeminormal B)
    (split : ∀ b : plus A B, ∃ (n : ℕ) (x : Fin n → powerBoundedSubring A),
      (∏ i, (b.val - algebraMap A B (x i : A))) = 0)
    (w : powerBoundedSubring A) (hw : IsPseudoUniformizer (w : A)) :
    PerfectoidCompletion B w p hw :=
  perfectoid_of_split_equations (perfectoid_approximation p A) hs split w hw

end Split
end ScottishTwenty
end
