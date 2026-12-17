module
public import LocalPerfectoid.Questions.Q20.OrbitCompare
public import Mathlib.RingTheory.TensorProduct.Maps

/-! # Geometric fibres of a tensor product of invariant algebras -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Vertical

open Polynomial Function MulSemiringAction

variable {A B E : Type} [CommRing A] [CommRing B] [Algebra A B]
    [CommRing E] [Algebra A E]

open scoped TensorProduct
open Algebra.TensorProduct
local notation "R" => E ⊗[A] B

theorem base_injective [Algebra.IsIntegral A B] [IsReduced E]
    (hi : Injective (algebraMap A B)) : Injective (algebraMap E (R)) := by
  intro a b hab
  apply SwanAscent.faithful
  funext Q
  have : Q.val.IsPrime := Q.property
  let L := AlgebraicClosure Q.val.ResidueField
  let k := algebraMap Q.val.ResidueField L
  let ψ := k.comp (algebraMap E Q.val.ResidueField)
  obtain ⟨χ, hχ⟩ := (algebraMap A B).exists_ringHom_comp_eq_of_isIntegral
    (ψ.comp (algebraMap A E)) (fun _ ↦ Algebra.IsIntegral.isIntegral _)
    (by rw [(RingHom.injective_iff_ker_eq_bot _).mp hi]; exact bot_le)
  let := (ψ.comp (algebraMap A E)).toAlgebra
  let f : E →ₐ[A] L := {ψ with commutes' := fun _ ↦ rfl}
  let g : B →ₐ[A] L := {χ with commutes' := fun a ↦ DFunLike.congr_fun hχ a}
  let u : R →ₐ[A] L := lift f g (fun _ _ ↦ Commute.all _ _)
  have hu (x : E) : u (algebraMap E (R) x) = ψ x := by
    change lift f g _ (x ⊗ₜ[A] (1 : B)) = ψ x
    rw [lift_tmul, map_one, mul_one]; rfl
  exact k.injective ((hu a).symm.trans ((congrArg u hab).trans (hu b)))

variable (H G : Type) [Group H] [Group G] [MulSemiringAction H E] [SMulCommClass H A E]
    [MulSemiringAction G B] [SMulCommClass G A B]

def joint (s : H × G) : R →ₐ[A] R :=
  Algebra.TensorProduct.map (toAlgHom A E s.1) (toAlgHom A B s.2)

lemma joint_tmul (s : H × G) (a : E) (b : B) :
    joint H G s (a ⊗ₜ[A] b) = (s.1 • a) ⊗ₜ[A] (s.2 • b) := rfl

lemma joint_one (x : R) : joint H G 1 x = x := by
  suffices h : joint H G 1 = AlgHom.id A (R) from DFunLike.congr_fun h _
  apply Algebra.TensorProduct.ext'
  intro a b
  rw [joint_tmul]; simp

lemma joint_mul (s t : H × G) (x : R) :
    joint H G (s * t) x = joint H G s (joint H G t x) := by
  suffices h : joint H G (s * t) = (joint H G s).comp (joint H G t) from DFunLike.congr_fun h _
  apply Algebra.TensorProduct.ext'
  intro a b
  rw [AlgHom.comp_apply, joint_tmul, joint_tmul, joint_tmul, Prod.fst_mul, Prod.snd_mul,
    mul_smul, mul_smul]

variable [Fintype G] [Algebra.IsInvariant A B G] {K : Type} [Field K]

omit [SMulCommClass G A B] in
private theorem right {f g : R →+* K}
    (h : f.comp (algebraMap A (R)) = g.comp (algebraMap A (R))) :
    ∃ s : G, ∀ b : B, f (1 ⊗ₜ[A] b) = g (1 ⊗ₜ[A] (s • b)) := by
  let j : B →ₐ[A] R := includeRight
  exact conjugate G (A := A) (f.comp j.toRingHom) (g.comp j.toRingHom)
    (RingHom.ext fun a ↦ by
      change f (j (algebraMap A B a)) = g (j (algebraMap A B a))
      rw [j.commutes]
      exact DFunLike.congr_fun h _)

omit [Fintype G] [Algebra.IsInvariant A B G] in
private theorem move {f g : R →+* K} {t : H} {s : G}
    (hl : ∀ a : E, f (a ⊗ₜ[A] 1) = g ((t • a) ⊗ₜ[A] 1))
    (hr : ∀ b : B, f (1 ⊗ₜ[A] b) = g (1 ⊗ₜ[A] (s • b))) :
    ∀ x, f x = g (joint H G (t, s) x) := by
  suffices he : f = g.comp (joint H G (t, s)).toRingHom from DFunLike.congr_fun he
  apply Algebra.TensorProduct.ringHom_ext
  · apply RingHom.ext; intro a
    change f (a ⊗ₜ[A] 1) = g (joint H G (t, s) (a ⊗ₜ[A] 1))
    rw [joint_tmul, MulSemiringAction.smul_one]
    exact hl a
  · apply RingHom.ext; intro b
    change f (1 ⊗ₜ[A] b) = g (joint H G (t, s) (1 ⊗ₜ[A] b))
    rw [joint_tmul, MulSemiringAction.smul_one]
    exact hr b

theorem joint_orbit [Fintype H] [Algebra.IsInvariant A E H]
    (f g : R →+* K) (h : f.comp (algebraMap A (R)) = g.comp (algebraMap A (R))) :
    ∃ s : H × G, ∀ x, f x = g (joint H G s x) := by
  let j : E →ₐ[A] R := includeLeft
  obtain ⟨t, ht⟩ := conjugate H (A := A) (f.comp j.toRingHom) (g.comp j.toRingHom)
    (RingHom.ext fun a ↦ by
      change f (j (algebraMap A E a)) = g (j (algebraMap A E a))
      rw [j.commutes]
      exact DFunLike.congr_fun h _)
  obtain ⟨s, hs⟩ := right G h
  exact ⟨(t, s), move H G ht hs⟩

theorem fixed_orbit (f g : R →+* K)
    (h : f.comp (algebraMap E (R)) = g.comp (algebraMap E (R))) :
    ∃ s : G, ∀ x, f x = g (joint H G (1, s) x) := by
  obtain ⟨s, hs⟩ := right G (f := f) (g := g) (RingHom.ext fun a ↦ by
    rw [RingHom.comp_apply, RingHom.comp_apply, IsScalarTower.algebraMap_apply A E (R)]
    exact DFunLike.congr_fun h _)
  exact ⟨s, move H G (fun a ↦ by rw [one_smul]; exact DFunLike.congr_fun h _) hs⟩

end ScottishTwenty.Vertical
end
