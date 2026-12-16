module
public import LocalPerfectoid.Questions.Q20.CriticalTensor

/-! # Geometric detection and descent along the generic model -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Critical.Data
open Polynomial Function TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 300000
variable {S A B ι : Type} [CommRing S] [CommRing A] [Algebra S A]
    [CommRing B] [Algebra A B] [Fintype ι] (D : Data S ι)
local notation "L" => A ⊗[S] D.Model
local notation "F" => D.F.map (algebraMap S A)
local notation "C₀" => AdjoinRoot (D.F.map (algebraMap S A))
local notation "r" => AdjoinRoot.root (D.F.map (algebraMap S A))
local notation "j" => (Algebra.TensorProduct.includeRight : D.Model →ₐ[S] (L))

section
variable {e : AdjoinRoot (D.F.map (algebraMap S A)) →ₐ[A] B} (he : Subintegral e.toRingHom)
    (f : B →ₐ[A] (A ⊗[S] D.Model))
    (hf : f (e (AdjoinRoot.root _)) = Algebra.TensorProduct.includeRight D.x)

include he hf in
lemma constant_at {u : D.Model} {b : B} (h : f b = j u) :
    ∀ i, D.At A i u := by
  intro i K _ _ _ _ _ g k hg hk
  have he' : (D.tensor g).comp f = (D.tensor k).comp f := by
    apply D.ext_root he
    rw [AlgHom.comp_apply,AlgHom.comp_apply,hf,D.tensor_val,D.tensor_val,hg,hk]
  rw [←D.tensor_val (A := A) g,←D.tensor_val (A := A) k,←h]
  exact DFunLike.congr_fun he' b

end
variable {M : Type} [CommRing M] [Algebra A M] [Algebra S M] [IsScalarTower S A M]
    (φ : D.Model →ₐ[S] M) (f : B →ₐ[A] M) {b : B} (hj : f b = φ D.x) (hi : Injective f)
include hj in
lemma constant_on_points {u : D.Model} (hu : ∀ i, D.At A i u)
    (K : Type) [Field K] [IsAlgClosed K] (g k : M →+* K)
    (h : g.comp f.toRingHom = k.comp f.toRingHom) :
    g (φ u) = k (φ u) := by
  let ρ := g.comp (algebraMap A M)
  let _ := ρ.toAlgebra
  let _ := (ρ.comp (algebraMap S A)).toAlgebra
  have : IsScalarTower S A K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have h' (a : A) : k (algebraMap A M a) = g (algebraMap A M a) := by
    rw [← f.commutes]
    exact DFunLike.congr_fun h.symm (algebraMap A B a)
  let G : M →ₐ[A] K := {g with commutes' := fun _ ↦ rfl}
  let H : M →ₐ[A] K := {k with commutes' := h'}
  apply D.all_at hu K ((G.restrictScalars S).comp φ) ((H.restrictScalars S).comp φ)
  change g (φ D.x) = k (φ D.x)
  rw [←hj]
  exact DFunLike.congr_fun h b

include hj hi in
lemma descend [Algebra.IsIntegral A M] [IsReduced M] (hs : SwanSeminormal B)
    (hres : ∀ q : Ideal B, [q.IsPrime] → PerfectField q.ResidueField)
    {u : D.Model} (hu : ∀ i, D.At A i u) :
    ∃ b : B, f b = φ u := by
  let _ : Algebra B M := f.toRingHom.toAlgebra
  have : IsScalarTower A B M := IsScalarTower.of_algebraMap_eq (fun a ↦ (f.commutes a).symm)
  have : Algebra.IsIntegral B M := Algebra.IsIntegral.tower_top (R := A)
  apply Descent.geometric (show Injective (algebraMap B M) from hi)
    hs hres
  exact D.constant_on_points φ f hj hu

end ScottishTwenty.Critical.Data
end
