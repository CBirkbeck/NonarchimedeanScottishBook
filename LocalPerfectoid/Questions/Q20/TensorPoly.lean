module
public import LocalPerfectoid.Questions.Q20.PerfectPoly
public import LocalPerfectoid.Questions.Q20.TensorCompletion
public import Mathlib.RingTheory.TensorProduct.MonoidAlgebra

/-! # Nilpotent fibres of the completed perfectoid polynomial algebra -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Purity
open TensorProduct AddMonoidAlgebra

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 260000

variable {R : Type} [CommRing R] (π : R) (D : Type)
   [CommRing D] [Algebra R D] (hd : IsNilpotent (algebraMap R D π))

def tensorPoly : D ⊗[R] perfectPoly π ≃ₐ[D] rootPoly D :=
  (tensorCompletion π (rootPoly R) D hd).symm.trans
    (AddMonoidAlgebra.scalarTensorEquiv R D)

theorem tensorPoly_symm_single (q : ℚ≥0) (x : D) :
    (tensorPoly π D hd).symm (single q x) =
      x ⊗ₜ[R] algebraMap (rootPoly R) (perfectPoly π) (single q 1) := by
  rw [tensorPoly,AlgEquiv.symm_trans_apply,scalarTensorEquiv_symm_single,
    AlgEquiv.symm_symm,tensorCompletion_tmul]

theorem tensorPoly_T :
    tensorPoly π D hd ((1:D) ⊗ₜ[R] T π) = single 1 1 :=
  (tensorPoly π D hd).toEquiv.eq_symm_apply.mp
    (tensorPoly_symm_single π D hd 1 1).symm

end ScottishTwenty.Purity
end
