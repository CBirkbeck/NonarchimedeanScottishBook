module
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.StronglyNoetherian
public import TauCeti.RingTheory.Huber.ModuleTopology.Pair
public import TauCeti.RingTheory.Huber.Pair.Finite.Basic
public import TauCeti.RingTheory.Huber.ModuleTopology.NaturallyComplete
import TauCeti.RingTheory.Huber.ClosedSubmodule
import TauCeti.RingTheory.Huber.TopologicallyFiniteType.Basic

/-! # Finite models over a complete strongly noetherian Tate pair -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Descent
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum Topology
set_option maxHeartbeats 1600000

variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]

/-- The natural topology of a finite module over a complete noetherian
Tate ring is complete and Hausdorff. -/
theorem finite_complete [IsNoetherianRing A]
    (M : Type) [AddCommGroup M] [Module A M] [Module.Finite A M] :
    IsNaturallyComplete A M := by
  have : (uniformity A).IsCountablyGenerated := by
    rw [uniformity_eq_comap_nhds_zero]
    infer_instance
  obtain ⟨n,q,hq⟩ := Module.Finite.exists_fin' A M
  exact (isNaturallyComplete_iff_isClosed_ker hq).mpr (isClosed_of_isNoetherian _)

variable [IsStronglyNoetherian A]
    (S : Pair A) (B : Type) [CommRing B] [Algebra A B] [Module.Finite A B]

/-- Realize the prescribed finite algebra as a complete strongly
noetherian sheafy Tate pair, finite in the sense used by Tau Ceti. -/
theorem finite_model :
    ∃ (_ : UniformSpace B) (_ : IsUniformAddGroup B) (_ : IsTopologicalRing B)
      (_ : IsTateRing B) (_ : CompleteSpace B) (_ : T2Space B)
      (_ : IsModuleTopology A B) (_ : IsStronglyNoetherian B)
      (T : Pair B) (_ : IsSheafyForEveryPresentation T.plus) (φ : S.Hom T),
      φ.toRingHom = algebraMap A B ∧ φ.IsFinite := by
  have : IsNoetherianRing A := isNoetherianRing_of_isStronglyNoetherian
    (by rw [IsUniformAddGroup.rightUniformSpace_eq]; infer_instance)
  let : TopologicalSpace B := moduleTopology A B
  have : IsModuleTopology A B := ⟨rfl⟩
  have : IsTopologicalRing B := IsModuleTopology.isTopologicalRing A B
  let : UniformSpace B := IsTopologicalAddGroup.rightUniformSpace B
  have : IsUniformAddGroup B := isUniformAddGroup_of_addCommGroup
  obtain ⟨hb,hb'⟩ := (isNaturallyComplete_iff (A := A) (M := B)).mp (finite_complete (A := A) B)
  have : IsTateRing B := IsTateRing.of_isModuleTopology (A := A)
  let T := S.finiteAlgebra B
  let φ := Pair.finiteAlgebra.algebraHom S B
  have he : φ.toRingHom = algebraMap A B := Pair.finiteAlgebra.algebraHom_toRingHom S B
  have hf : φ.IsFinite := by
    apply Pair.Hom.isFinite_of_finite_of_isIntegral_plus
    · rw [he]
      exact RingHom.finite_algebraMap.mpr inferInstance
    · intro b hb
      rw [he]
      exact (S.mem_finiteAlgebra_plus B).mp hb
  have hs := hf.isTopologicallyFiniteType.isTopologicallyFiniteType_toRingHom.isStronglyNoetherian
  exact ⟨inferInstance,inferInstance,inferInstance,inferInstance,hb,hb',inferInstance,hs,
    T,isSheafyForEveryPresentation_of_isStronglyNoetherian T.isRingOfIntegralElements,φ,he,hf⟩

end ScottishTwentyFive.Eventual.Descent
end
