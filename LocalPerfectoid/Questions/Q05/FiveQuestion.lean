module

public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.TensorProduct.Basic
public import LocalPerfectoid.Questions.Q05.FiveTate
public import TauCeti.RingTheory.WittVector.PadicInt
public import TauCeti.RingTheory.Perfectoid.PerfectRing
public import TauCeti.RingTheory.Huber.Normed

@[expose] public section

/-! # Hansen's question on extending scalars by Witt vectors

The p-adic integers act on the power-bounded elements by restriction of
the structure map and on Witt vectors by the canonical Witt vector map.
After taking the algebraic tensor product we complete for the single
ideal (p), and then invert p with the resulting Tate topology.
-/

open scoped TensorProduct
open TauCeti.Huber TauCeti.Perfectoid

namespace ScottishBookQuestions
noncomputable section

variable (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [IsTateRing A] [Algebra ℚ_[p] A] [ContinuousSMul ℚ_[p] A]
    {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [IsTateRing R]
    [CharP R p] (S : Pair R)

/-- The restriction of the given structure map to p-adic integers. -/
def scalars5 : ℤ_[p] →+* powerBoundedSubring A :=
  ((algebraMap ℚ_[p] A).comp (algebraMap ℤ_[p] ℚ_[p])).codRestrict _ fun z => by
    obtain ⟨π,hπ⟩ := IsTateRing.exists_isPseudoUniformizer (A := ℚ_[p])
    apply mem_powerBoundedSubring.mpr
    apply IsPowerBounded.map_of_isPseudoUniformizer hπ
      (continuous_algebraMap ℚ_[p] A).continuousAt
    apply IsPowerBounded.of_norm_le_one
    rw [PadicInt.algebraMap_apply,PadicInt.norm_coe]
    exact PadicInt.norm_le_one z

def wittScalars5 : ℤ_[p] →+* WittVector p S.plus :=
  letI : CharP S.plus p := (S.plus.subtype.charP_iff Subtype.val_injective p).mpr inferInstance
  TauCeti.WittVector.padicIntHom p S.plus

abbrev rawTensor5 :=
  letI := (scalars5 p A).toAlgebra
  letI := (wittScalars5 p S).toAlgebra
  WittVector p S.plus ⊗[ℤ_[p]] (powerBoundedSubring A)

abbrev completedTensor5 :=
  AdicCompletion (Ideal.span {(p : rawTensor5 p A S)}) (rawTensor5 p A S)

/-- Invert p in the p-adically completed tensor, taking the image of the
integral model as a ring of definition, with ideal of definition (p). -/
abbrev hansenRing := ScottishFive.TateModel p (completedTensor5 p A S)

/-- The general statement at the prime p, without assumptions on A of
completeness, finite generation or a distinguished norm. -/
def Question5 : Prop :=
  ∀ (A : Type) [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A]
    [Algebra ℚ_[p] A] [ContinuousSMul ℚ_[p] A] [IsStablyUniform A]
    {R : Type} [CommRing R] [UniformSpace R] [IsUniformAddGroup R] [IsTopologicalRing R]
    [IsTateRing R] [CompleteSpace R] [T2Space R] [CharP R p] [IsPerfectoidTateRing p R] (S : Pair R), IsStablyUniform (hansenRing p A S)

end
end ScottishBookQuestions
