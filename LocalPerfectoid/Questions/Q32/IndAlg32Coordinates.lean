module
public import LocalPerfectoid.Questions.Q32.IndAlg32Presentation
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.RingTheory.Finiteness.Quotient
public import TauCeti.Topology.Algebra.Module.ModuleTopology

/-!
# Coordinates for a domain finite over a subdomain

A single nonzero scalar sends a finite family of generators into the span
of a linearly independent subfamily. Applying this to T/J over its
coefficient quotient gives finite coordinates for prime ideals J.
-/

@[expose] public section
noncomputable section
namespace LocalPerfectoid.ScottishBook.IndAlg32

open TensorProduct Topology

theorem finite_domain_embedding (R B : Type) [CommRing R] [IsDomain R] [CommRing B]
    [IsDomain B] [Algebra R B] [FaithfulSMul R B] [Module.Finite R B] :
    ∃ (ι : Type) (_ : Fintype ι) (u : B →ₗ[R] (ι → R)), Function.Injective u := by
  classical
  obtain ⟨n,v,hv⟩ := Module.Finite.exists_fin (R := R) (M := B)
  obtain ⟨s,hs,a,ha,hm⟩ := exists_linearIndepOn_smul_mem_span hv
  let w : s → B := fun i => v i.val
  have hw : LinearIndependent R w := hs
  let b := Module.Basis.span hw
  have hmw (x : B) : a • x ∈ Submodule.span R (Set.range w) := by
    have h : Set.range w = v '' s := by
      ext y
      exact ⟨fun ⟨i,hi⟩ => ⟨i,i.property,hi⟩,fun ⟨i,hi,e⟩ => ⟨⟨i,hi⟩,e⟩⟩
    rw [h]
    exact hm x
  let u := (LinearMap.lsmul R B a).codRestrict (Submodule.span R (Set.range w)) hmw
  refine ⟨s,inferInstance,b.equivFun.toLinearMap.comp u,b.equivFun.injective.comp ?_⟩
  intro x y hxy
  have hx : a • x = a • y := congrArg Subtype.val hxy
  rw [Algebra.smul_def,Algebra.smul_def] at hx
  exact mul_left_cancel₀ (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R B) |>.mpr ha) hx

theorem prime_embedding (S : Type) {T : Type} [CommRing S] [CommRing T] [Algebra S T]
    (J : Ideal T) [J.IsPrime] [Module.Finite S (T ⧸ J)] :
    ∃ (ι : Type) (_ : Fintype ι)
      (u : (T ⧸ J) →ₗ[S] (ι → (S ⧸ J.comap (algebraMap S T)))), Function.Injective u := by
  have : Module.Finite (S ⧸ J.under S) (T ⧸ J) :=
    Module.Finite.of_restrictScalars_finite S _ _
  obtain ⟨ι,hι,u,hu⟩ := finite_domain_embedding (S ⧸ J.under S) (T ⧸ J)
  exact ⟨ι,hι,u.restrictScalars S,hu⟩

theorem pi_equiv {S : Type} (D : Type) [CommRing S] [CommRing D] [Algebra S D]
    [TopologicalSpace D] [IsTopologicalRing D]
    (I : Ideal S) (ι : Type) [Fintype ι]
    [TopologicalSpace (D ⊗[S] (ι → (S ⧸ I)))] [IsModuleTopology D (D ⊗[S] (ι → (S ⧸ I)))] :
    Nonempty ((D ⊗[S] (ι → (S ⧸ I))) ≃L[D] (ι → (D ⧸ I.map (algebraMap S D)))) := by
  classical
  let e := TensorProduct.piRight S D D (fun _ : ι => S ⧸ I)
  let d := (Algebra.TensorProduct.quotIdealMapEquivTensorQuot D I).symm.toLinearEquiv
  let g := e.trans (LinearEquiv.piCongrRight fun _ => d)
  exact ⟨g.toContinuousLinearEquivOfIsModuleTopology⟩

end LocalPerfectoid.ScottishBook.IndAlg32
