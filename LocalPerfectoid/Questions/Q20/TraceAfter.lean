module
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.LocalProperties.Reduced

/-! # Passage from the reduced localization to arbitrary base changes -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell
open TensorProduct

theorem tensor_span {A B ι : Type} [CommRing A] [CommRing B] [Algebra A B]
    (b : ι → B) (hb : Submodule.span A (Set.range b) = ⊤)
    (S : Type) [CommRing S] [Algebra A S] :
    Submodule.span S (Set.range (fun i ↦ (1 : S) ⊗ₜ[A] b i)) = ⊤ := by
  have h := congrArg (Submodule.baseChange S) hb
  rw [Submodule.baseChange_span, Submodule.baseChange_top, ← Set.range_comp] at h
  exact h

/-- Checking on the reduced localization already detects étaleness after
arbitrary scalar extension where the denominator is a unit. -/
theorem etale_after (A B : Type) [CommRing A] [CommRing B] [Algebra A B]
    [IsReduced B] (d : A)
    (h : ∀ (R : Type) [CommRing R] [Algebra A R] [IsReduced (R ⊗[A] B)],
      IsUnit (algebraMap A R d) → Algebra.Etale R (R ⊗[A] B))
    (S : Type) [CommRing S] [Algebra A S] (hd : IsUnit (algebraMap A S d)) :
    Algebra.Etale S (S ⊗[A] B) := by
  let R := Localization.Away d
  let j : R →+* S := IsLocalization.Away.lift d hd
  let _ := j.toAlgebra
  have : IsScalarTower A R S := IsScalarTower.of_algebraMap_eq
    (fun a ↦ (IsLocalization.Away.lift_eq d hd a).symm)
  have : IsReduced (R ⊗[A] B) := by
    let _ := Algebra.TensorProduct.rightAlgebra (R := A) (A := R) (B := B)
    let e := IsLocalization.Away.tensorRightEquiv B d R
    exact isReduced_of_injective e.toRingHom e.injective
  have := h R (IsLocalization.Away.algebraMap_isUnit d)
  exact Algebra.Etale.of_equiv (Algebra.TensorProduct.cancelBaseChange A R S S B)

end ScottishTwenty.Shell
end
