module
public import TauCeti.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.TensorProduct.Basic

/-! # A nilpotent base change removes the completion -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Purity
open Function TensorProduct

set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 260000

variable {R : Type} [CommRing R] (π : R) (S D : Type)
   [CommRing S] [Algebra R S] [CommRing D] [Algebra R D]

local notation "I" => Ideal.span ({algebraMap R S π} : Set S)
local notation "M" => AdicCompletion (I) S

def tensorCompletionMap : D ⊗[R] S →ₐ[D] D ⊗[R] (M) :=
  Algebra.TensorProduct.map (AlgHom.id D D) (IsScalarTower.toAlgHom R S (M))

lemma tensorCompletionMap_tmul (x : D) (s : S) :
    tensorCompletionMap π S D (x ⊗ₜ[R] s) =
      x ⊗ₜ[R] (algebraMap S (M) s) :=
  Algebra.TensorProduct.map_tmul _ _ _ _

lemma tensorCompletionMap_surj (hd : IsNilpotent (algebraMap R D π)) :
    Surjective (tensorCompletionMap π S D) := by
  obtain ⟨n,hn⟩ := hd
  intro x
  induction x with

  | add x y hx hy =>
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    exact ⟨a+b,map_add ..⟩
  | tmul d m =>
    obtain ⟨b,hb⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow
      (Submodule.fg_span_singleton (algebraMap R S π)) n m
    rw [Ideal.map_pow, Ideal.map_span,Set.image_singleton,Ideal.span_singleton_pow,
      Ideal.mem_span_singleton] at hb
    obtain ⟨y,hy⟩ := hb
    refine ⟨d ⊗ₜ[R] b, ?_⟩
    rw [tensorCompletionMap_tmul,eq_comm,← sub_eq_zero, ← tmul_sub,hy,
      ← IsScalarTower.algebraMap_apply R S (M),← map_pow, ← Algebra.smul_def,
      ← TensorProduct.smul_tmul,Algebra.smul_def,map_pow,hn,zero_mul,zero_tmul]

lemma tensorCompletionMap_inj (hd : IsNilpotent (algebraMap R D π)) :
    Injective (tensorCompletionMap π S D) := by
  obtain ⟨n,hn⟩ := hd
  let k := (Algebra.TensorProduct.includeRight : S →ₐ[R] D ⊗[R] S)
  have hk : (I)^n ≤ RingHom.ker k.toRingHom := by
    rw [Ideal.span_singleton_pow,Ideal.span_singleton_le_iff_mem,RingHom.mem_ker]
    change k _ = _
    rw [map_pow,AlgHom.commutes,IsScalarTower.algebraMap_apply R D (D ⊗[R] S),← map_pow, hn,map_zero]
  let l := (Ideal.Quotient.lift _ k.toRingHom hk).comp (AdicCompletion.evalₐ (I) n).toRingHom
  have hl (x : S) : l (algebraMap S (M) x) = k x := by
    change Ideal.Quotient.lift _ k.toRingHom hk (AdicCompletion.evalₐ (I) n
      (algebraMap S (M) x)) = _
    rw [AdicCompletion.algebraMap_apply,AdicCompletion.evalₐ_of]
    rfl
  let l' : (M) →ₐ[R] D ⊗[R] S := { l with
    commutes' := fun x ↦ by
      change l _ = _
      rw [IsScalarTower.algebraMap_apply R S (M),hl,AlgHom.commutes] }
  let z := AlgHom.liftEquiv R D (M) (D ⊗[R] S) l'
  apply LeftInverse.injective (g := z)
  intro x
  induction x with

  | add a b ha hb => rw [map_add,map_add,ha,hb]
  | tmul d s =>
    rw [tensorCompletionMap_tmul]
    change d • l (algebraMap S (M) s) = _
    rw [hl]
    change d • ((1:D) ⊗ₜ[R] s) = _
    rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]

def tensorCompletion (hd : IsNilpotent (algebraMap R D π)) :
    D ⊗[R] S ≃ₐ[D] D ⊗[R] (M) :=
  AlgEquiv.ofBijective (tensorCompletionMap π S D)
    ⟨tensorCompletionMap_inj π S D hd,tensorCompletionMap_surj π S D hd⟩

lemma tensorCompletion_tmul (hd : IsNilpotent (algebraMap R D π)) (x : D) (s : S) :
    tensorCompletion π S D hd (x ⊗ₜ[R] s) = x ⊗ₜ[R] (algebraMap S (M) s) :=
  tensorCompletionMap_tmul π S D x s

end ScottishTwenty.Purity
end
