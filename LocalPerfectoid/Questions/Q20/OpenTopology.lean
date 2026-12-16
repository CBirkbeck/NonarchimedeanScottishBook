module
public import LocalPerfectoid.Questions.Q20.OpenCuts
public import LocalPerfectoid.Questions.Q20.EtaleLattice

/-! # Open actions and embeddings in the finite module topology -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell
open TensorProduct Function TauCeti TauCeti.Huber TauCeti.Perfectoid Topology UniformSpace Polynomial

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 260000


variable {S T : Type} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S]
    [CommRing T] [TopologicalSpace T] [IsTopologicalRing T] [Algebra S T]
    [IsModuleTopology S T] (G : Type) [Group G] [MulSemiringAction G T] [SMulCommClass G S T]

omit [IsTopologicalRing S] in
include S in
theorem continuous_smul (g : G) : Continuous (MulSemiringAction.toRingHom G T g) :=
  IsModuleTopology.continuous_of_linearMap (MulSemiringAction.toAlgHom S T g).toLinearMap

omit [IsTopologicalRing T] in
/-- A topological splitting after averaging, even if the order is
not a unit on the base before localization. -/
theorem open_embedding [Fintype G] [Algebra.IsInvariant S T G]
    (hi : Injective (algebraMap S T)) (hu : IsUnit (Fintype.card G:S)) :
    IsEmbedding (algebraMap S T) := by
  obtain ⟨t,ht⟩ := trace G hi
  have ht1 : t 1 = Fintype.card G := by
    apply hi
    simp only [ht,MulSemiringAction.smul_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      mul_one,map_natCast]
  let r : T →ₗ[S] S := (↑hu.unit⁻¹ : S) • t
  have hr : LeftInverse r (algebraMap S T) := by
    intro a
    change (↑hu.unit⁻¹ : S) * t (algebraMap S T a) = a
    rw [show algebraMap S T a = a • (1:T) by simp [Algebra.smul_def],map_smul,ht1,
      smul_eq_mul,mul_left_comm,show (↑hu.unit⁻¹ : S) * ↑(Fintype.card G) = 1 from hu.unit.inv_mul,mul_one]
  exact hr.isEmbedding (IsModuleTopology.continuous_of_linearMap r) (continuous_algebraMap S T)

namespace OpenTensor
open scoped TensorProduct
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra A S] [Algebra A T]
    [TopologicalSpace (S ⊗[A] B)] [IsModuleTopology S (S ⊗[A] B)]
    [TopologicalSpace (T ⊗[A] B)] [IsModuleTopology T (T ⊗[A] B)]
    [IsTopologicalRing (T ⊗[A] B)]

omit [IsTopologicalRing S] [IsTopologicalRing T] [Algebra S T] [IsModuleTopology S T] in
theorem change_continuous (φ : S →+* T) (hφ : ∀ a, φ (algebraMap A S a) = algebraMap A T a)
    (hc : Continuous φ) : Continuous (change A B φ hφ) := by
  apply IsModuleTopology.continuous_of_ringHom (R := S)
  exact ((continuous_algebraMap T (T ⊗[A] B)).comp hc).congr
    fun x ↦ (change_scalar A B φ hφ x).symm

end OpenTensor

end ScottishTwenty.Shell
end
