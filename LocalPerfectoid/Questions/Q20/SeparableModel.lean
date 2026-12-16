module
public import LocalPerfectoid.Questions.Q20.PassSwan
public import LocalPerfectoid.Questions.Q20.Transfer
public import LocalPerfectoid.Questions.Q20.EtaleTest
public import LocalPerfectoid.Questions.Q20.EtaleModel

/-! # An integral polynomial with unit discriminant -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.SwanObject
open Function TauCeti TauCeti.Huber TauCeti.Perfectoid Topology UniformSpace Polynomial

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 260000

variable (p : ℕ) [hp : Fact p.Prime] {A : Type} [CommRing A] [UniformSpace A]
    [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A]
    [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A]

open TensorProduct
local notation "S" => powerBoundedSubring A

theorem of_separable {H : (S)[X]} (hH : H.Monic) (hs : H.Separable)
    (w : S) (hw : IsPseudoUniformizer (w:A)) :
    let _ : Module.Finite A (AdjoinRoot (H.map (algebraMap (S) A))) := (hH.map _).finite_adjoinRoot
    Statement p w hw (AdjoinRoot (H.map (algebraMap (S) A))) := by
  intro _
  obtain ⟨a,b,he⟩ := hs
  have : Algebra.Etale (S) (AdjoinRoot H) :=
    Critical.etale_of_identity H a b hH (by rw [mul_comm (derivative H),mul_comm H,add_comm,he])
  have : Module.Finite (S) (AdjoinRoot H) := hH.finite_adjoinRoot
  let Q := H.map (algebraMap (S) A)
  let g := AdjoinRoot.mapAlgHom (Algebra.ofId (S) A) H Q dvd_rfl
  let f : A ⊗[↥(S)] AdjoinRoot H →ₐ[A] AdjoinRoot Q :=
    Algebra.TensorProduct.lift (Algebra.ofId A _) g (fun _ _ ↦ Commute.all _ _)
  have hf : Surjective f := by
    have hx : f ((1:A) ⊗ₜ[↥(S)] AdjoinRoot.root H) = AdjoinRoot.root Q := by
      unfold f
      rw [Algebra.TensorProduct.lift_tmul,map_one,one_mul]
      exact AdjoinRoot.map_root (algebraMap (S) A) H Q dvd_rfl
    intro x
    obtain ⟨P,rfl⟩ := AdjoinRoot.mk_surjective (g := Q) x
    refine ⟨aeval ((1:A) ⊗ₜ[↥(S)] AdjoinRoot.root H) P,?_⟩
    rw [←aeval_algHom_apply,hx,AdjoinRoot.aeval_eq]
  exact of_completion p w hw (of_surjection p w hw f hf
    (Content.perfectoid_of_etale_model (Algebra.TensorProduct.comm (S) (AdjoinRoot H) A) w hw))

end ScottishTwenty.SwanObject
end
