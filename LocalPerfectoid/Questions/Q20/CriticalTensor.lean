module
public import LocalPerfectoid.Questions.Q20.CriticalRoot
public import LocalPerfectoid.Questions.Q20.EtaleModel
public import LocalPerfectoid.Questions.Q20.RootDescent
public import LocalPerfectoid.Questions.Q20.SwanObject
public import LocalPerfectoid.Questions.Q20.Geometric

/-! # The generic model covers the original monogenic algebra -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Critical.Data
open Polynomial Function TensorProduct
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 300000
variable {S A B ι : Type} [CommRing S] [CommRing A] [Algebra S A]
    [CommRing B] [Algebra A B] [Fintype ι] (D : Data S ι)
local notation "L" => A ⊗[S] D.Model
local notation "F" => D.F.map (algebraMap S A)
local notation "C₀" => AdjoinRoot (D.F.map (algebraMap S A))
local notation "r" => AdjoinRoot.root (D.F.map (algebraMap S A))
local notation "j" => (Algebra.TensorProduct.includeRight : D.Model →ₐ[S] (L))

theorem tensor_exists (hS : SwanSeminormal A) {e : (C₀) →ₐ[A] B} (he : Subintegral e.toRingHom) :
    ∃ f : B →ₐ[A] (L), f (e r) = j D.x := by
  have h : SwanSeminormal (L) := Content.etale_swan hS
  have hx : aeval (R := A) (j D.x) (F) = 0 := by
    rw [aeval_map_algebraMap,aeval_algHom_apply,D.exists_xy.1,map_zero]
  let z : A →ₐ[A] (L) := Algebra.ofId A (L)
  let l := AdjoinRoot.liftAlgHom (F) z (j D.x) (by exact hx)
  obtain ⟨f,hf⟩ := he.algebra_lift h l
  refine ⟨f,(hf _).trans ?_⟩
  unfold l
  exact AdjoinRoot.liftAlgHom_root _ _ _ _
variable {K : Type} [Field K] [Algebra S K] [Algebra A K] [IsScalarTower S A K]

def tensor (g : D.Model →ₐ[S] K) : (L) →ₐ[A] K :=
  Algebra.TensorProduct.lift (Algebra.ofId A K) g (fun _ _ ↦ Commute.all _ _)

lemma tensor_val (g : D.Model →ₐ[S] K) (u : D.Model) :
    D.tensor g (j u) = g u := by
  change D.tensor g (1 ⊗ₜ[S] u) = _
  rw [tensor,Algebra.TensorProduct.lift_tmul,map_one,one_mul]

variable {e : AdjoinRoot (D.F.map (algebraMap S A)) →ₐ[A] B} (he : Subintegral e.toRingHom)
    (f : B →ₐ[A] (A ⊗[S] D.Model)) (hf : f (e (AdjoinRoot.root _)) = Algebra.TensorProduct.includeRight D.x)

include he in
lemma ext_root {K : Type} [Field K] [Algebra A K] (g k : B →ₐ[A] K)
    (h : g (e r) = k (e r)) : g = k := by
  have h' : g.toRingHom.comp e.toRingHom = k.toRingHom.comp e.toRingHom := by
    apply AdjoinRoot.ringHom_ext _ h
    exact RingHom.ext fun a ↦ show g (e (algebraMap A _ a)) = k (e (algebraMap A _ a)) from
      by rw [e.commutes,g.commutes,k.commutes]
  exact DFunLike.ext _ _ (fun b ↦ DFunLike.congr_fun
    (he.unique g.toRingHom k.toRingHom (DFunLike.congr_fun h')) b)

include he hf in
lemma factors [IsAlgClosed K] (g : B →ₐ[A] K) :
    ∃ h : (L) →ₐ[A] K, h.comp f=g := by
  have hx : aeval (g (e r)) D.F = 0 := by
    rw [←aeval_map_algebraMap A,aeval_algHom_apply,aeval_algHom_apply,
      AdjoinRoot.aeval_eq,AdjoinRoot.mk_self,map_zero,map_zero]
  obtain ⟨l,hl⟩ := D.point _ hx
  refine ⟨D.tensor l,D.ext_root he _ _ ?_⟩
  rw [AlgHom.comp_apply,hf,D.tensor_val,hl]

include he hf in
lemma factors_ring {W : Type} [Field W] [IsAlgClosed W] (l : B →+* W) :
    ∃ a : (L) →+* W, a.comp f.toRingHom = l := by
  let ρ := l.comp (algebraMap A B)
  let _ := ρ.toAlgebra
  let _ := (ρ.comp (algebraMap S A)).toAlgebra
  have : IsScalarTower S A W := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let g : B →ₐ[A] W := { l with commutes' := fun _ ↦ rfl }
  obtain ⟨a,ha⟩ := D.factors he f hf g
  exact ⟨a.toRingHom,congrArg AlgHom.toRingHom ha⟩

include he hf in
lemma tensor_injective (hs : SwanSeminormal B) : Injective f := by
  have : IsReduced B := reduced_of_swan hs
  intro u v h
  apply SwanAscent.faithful
  funext Q
  have : Q.val.IsPrime := Q.property
  let K := AlgebraicClosure Q.val.ResidueField
  let l := (algebraMap Q.val.ResidueField K).comp (algebraMap B Q.val.ResidueField)
  obtain ⟨a,ha⟩ := D.factors_ring he f hf l
  apply (algebraMap Q.val.ResidueField K).injective
  change l u = l v
  rw [←ha,RingHom.comp_apply,RingHom.comp_apply]
  exact congrArg a h

end ScottishTwenty.Critical.Data
end
