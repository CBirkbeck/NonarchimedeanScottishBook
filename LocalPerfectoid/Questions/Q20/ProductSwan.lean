module
public import LocalPerfectoid.Questions.Q20.ProductOrbit

/-! # Two invariant structures on the seminormalized tensor product -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Vertical

open Polynomial Function MulSemiringAction

variable {A B E : Type} [CommRing A] [CommRing B] [Algebra A B]
    [CommRing E] [Algebra A E]

open scoped TensorProduct
open Algebra.TensorProduct
local notation "R" => E ⊗[A] B


variable (H G : Type) [Group H] [Group G] [MulSemiringAction H E] [SMulCommClass H A E]
    [MulSemiringAction G B] [SMulCommClass G A B]

private def relative (s : G) : R →ₐ[E] R :=
  { (joint H G (A := A) (E := E) (B := B) (1,s)).toRingHom with
    commutes' := fun e ↦ by
      change joint H G (1,s) (e ⊗ₜ[A] (1:B)) = e ⊗ₜ[A] (1:B)
      rw [joint_tmul,one_smul,MulSemiringAction.smul_one] }

private lemma relative_mul (s t : G) (x : R) :
    relative H G (s*t) x = relative H G s (relative H G t x) := by
  have h := joint_mul H G (1,s) (1,t) x
  rw [Prod.mk_mul_mk,one_mul] at h
  exact h

variable [Fintype G] [Algebra.IsInvariant A B G] [Fintype H] [Algebra.IsInvariant A E H]

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 250000 in
/-- Pass to an auxiliary faithful invariant algebra, then take the
seminormalization of the tensor product. Both group actions have the
expected fixed rings even in positive or mixed characteristic. -/
theorem base_change (hA : SwanSeminormal A) (hE : SwanSeminormal E)
    (hf : ∀ q : Ideal A, ∀ [q.IsPrime], PerfectField q.ResidueField)
    (hf' : ∀ q : Ideal E, ∀ [q.IsPrime], PerfectField q.ResidueField)
    (hi : Injective (algebraMap A B)) (hi' : Injective (algebraMap A E)) :
    ∃ (D : Type) (_ : CommRing D) (_ : Algebra A D) (_ : Algebra E D)
      (_ : IsScalarTower A E D) (_ : Algebra.IsIntegral A D) (_ : Algebra.IsIntegral E D)
      (_ : MulSemiringAction (H × G) D) (_ : SMulCommClass (H × G) A D)
      (_ : Algebra.IsInvariant A D (H × G)) (_ : MulSemiringAction G D)
      (_ : SMulCommClass G E D) (_ : Algebra.IsInvariant E D G),
      Injective (algebraMap A D) ∧ Injective (algebraMap E D) ∧
      SwanSeminormal D ∧ Nonempty (B →ₐ[A] D) := by
  have := reduced_of_swan hE
  have := Algebra.IsInvariant.isIntegral A B G
  have := Algebra.IsInvariant.isIntegral A E H
  have : Algebra.IsIntegral A (R) := Algebra.IsIntegral.trans E
  have hk : Injective (algebraMap E (R)) := base_injective hi
  have hl : Injective (algebraMap A (R)) := by
    rw [IsScalarTower.algebraMap_eq A E (R)]
    exact hk.comp hi'
  let D := SwanObject.ring (R)
  let : Algebra A D := ((algebraMap (R) D).comp (algebraMap A (R))).toAlgebra
  let : Algebra E D := ((algebraMap (R) D).comp (algebraMap E (R))).toAlgebra
  have : IsScalarTower A (R) D := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower E (R) D := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower A E D := IsScalarTower.of_algebraMap_eq fun a ↦ by
    rw [IsScalarTower.algebraMap_apply A (R) D,IsScalarTower.algebraMap_apply A E (R),
      IsScalarTower.algebraMap_apply E (R) D]
  have : Algebra.IsIntegral A D := Algebra.IsIntegral.trans (R)
  have : Algebra.IsIntegral E D := Algebra.IsIntegral.trans (R)
  have hD : SwanSeminormal D := SwanObject.swan (R)
  let j := IsScalarTower.toAlgHom A (R) D
  let k := IsScalarTower.toAlgHom E (R) D
  obtain ⟨h₁,act,hc,hInv,_⟩ := Ordered.lift_action (S := ↥D) hA hf hD (j := j)
    (SwanObject.subintegral (R)) hl (joint H G) (joint_one H G) (joint_mul H G)
    (fun K _ ↦ joint_orbit H G)
  obtain ⟨h₂,act',hc',hInv',_⟩ := Ordered.lift_action (S := ↥D) hE hf' hD (j := k)
    (SwanObject.subintegral (R)) hk (relative H G) (joint_one H G) (relative_mul H G)
    (fun K _ ↦ fixed_orbit H G)
  exact ⟨D,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    act,hc,hInv,act',hc',hInv',h₁,h₂,hD,⟨j.comp includeRight⟩⟩

end ScottishTwenty.Vertical
end
