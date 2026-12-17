module
public import LocalPerfectoid.Questions.Q20.FlatAt
public import Mathlib.RingTheory.TensorProduct.Maps

/-! # Towers of covers on nilpotent thickenings -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Purity.FlatAt
open TensorProduct

variable {R S C : Type} [CommRing R] [CommRing S] [CommRing C] [Algebra R S] [Algebra R C]
    {π : R}

theorem of_faithfullyFlat (π : R) (C : Type) [CommRing C] [Algebra R C]
    [Module.FaithfullyFlat R C] : FlatAt π C := fun _ _ _ _ ↦ inferInstance

theorem free (π : R) (C : Type) [CommRing C] [Algebra R C] [Module.Free R C]
    [Nontrivial C] : FlatAt π C := of_faithfullyFlat π C

theorem free_injective (π : R) [Module.Free R C]
    (hi : Function.Injective (algebraMap R C)) : FlatAt π C := by
  rcases subsingleton_or_nontrivial C with h | h
  · have := hi.subsingleton
    intro D _ _ _
    have := (algebraMap R D).codomain_trivial
    exact { toFlat := inferInstance
            submodule_ne_top := fun m hm ↦ (hm.ne_top (Subsingleton.elim _ _)).elim }
  · exact free π C

variable [Algebra S C] [IsScalarTower R S C]

theorem trans (hf : FlatAt π S) (hg : FlatAt (algebraMap R S π) C) : FlatAt π C := by
  intro D _ _ hD
  let E := S ⊗[R] D
  let : Algebra D E := Algebra.TensorProduct.rightAlgebra
  have : Module.FaithfullyFlat D (D ⊗[R] S) := hf D hD
  have : Module.FaithfullyFlat D E :=
    Module.FaithfullyFlat.of_linearEquiv _ _
      (Algebra.TensorProduct.commRight R D S).symm.toLinearEquiv
  have he : algebraMap S E (algebraMap R S π) = algebraMap D E (algebraMap R D π) := by
    change (algebraMap R S π) ⊗ₜ[R] (1 : D) = (1 : S) ⊗ₜ[R] algebraMap R D π
    simpa only [Algebra.smul_def, mul_one] using (smul_tmul π (1 : S) (1 : D))
  have : Module.FaithfullyFlat E (E ⊗[S] C) :=
    hg E (he.symm ▸ hD.map (algebraMap D E))
  let : Algebra D (E ⊗[S] C) :=
    ((algebraMap E (E ⊗[S] C)).comp (algebraMap D E)).toAlgebra
  have : IsScalarTower D E (E ⊗[S] C) := by infer_instance
  have : Module.FaithfullyFlat D (E ⊗[S] C) :=
    Module.FaithfullyFlat.trans D E _
  let e := ((Algebra.TensorProduct.comm S E C).toRingEquiv.trans
    (Algebra.TensorProduct.cancelBaseChange R S S C D).toRingEquiv).trans
    (Algebra.TensorProduct.comm R C D).toRingEquiv
  have comm (d : D) : e (algebraMap E (E ⊗[S] C) (algebraMap D E d)) =
      algebraMap D (D ⊗[R] C) d := by
    change d ⊗ₜ[R] ((1 : S) • (1 : C)) = d ⊗ₜ[R] (1 : C)
    rw [one_smul]
  let u : (E ⊗[S] C) ≃ₗ[D] (D ⊗[R] C) :=
    { e.toAddEquiv with
      map_smul' := fun d x ↦ by
        change e (d • x) = d • e x
        rw [← IsScalarTower.algebraMap_smul E d x]
        refine (congrArg e (Algebra.smul_def (algebraMap D E d) x)).trans ?_
        rw [map_mul, comm]
        exact (Algebra.smul_def _ _).symm }
  exact Module.FaithfullyFlat.of_linearEquiv _ _ u.symm

end ScottishTwenty.Purity.FlatAt
end
