module
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.TensorProduct.Basic

/-! # Testing faithful flatness on nilpotent thickenings -/

@[expose] public section
namespace ScottishTwenty.Purity
open TensorProduct

/-- Faithful flatness after every base change on which π becomes
nilpotent. In particular this tests all quotients modulo π^n. -/
def FlatAt {R : Type} [CommRing R] (π : R) (C : Type) [CommRing C] [Algebra R C] : Prop :=
  ∀ (D : Type) [CommRing D] [Algebra R D], IsNilpotent (algebraMap R D π) →
    Module.FaithfullyFlat D (D ⊗[R] C)

end ScottishTwenty.Purity
