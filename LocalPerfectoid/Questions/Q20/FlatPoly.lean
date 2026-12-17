module
public import LocalPerfectoid.Questions.Q20.FlatCompletion
public import LocalPerfectoid.Shared.PerfectPolyFrob
public import Mathlib.LinearAlgebra.FreeModule.Basic

/-! # Faithfully flat covers by completed monoid algebras -/

@[expose] public section
namespace ScottishTwenty.Purity.FlatAt
open AddMonoidAlgebra

variable {R : Type} [CommRing R] (π : R) (M : Type) [AddCommMonoid M]

theorem addMonoidAlgebra : FlatAt π (AddMonoidAlgebra R M) := by
  have : Module.Free R (AddMonoidAlgebra R M) := by infer_instance
  apply free_injective π
  intro a b h
  have e := congrArg (fun z : AddMonoidAlgebra R M ↦ z.coeff 0) h
  change (single (0 : M) a).coeff 0 = (single (0 : M) b).coeff 0 at e
  simpa using e

theorem completePoly :
    FlatAt π (AdicCompletion (Ideal.span {algebraMap R (AddMonoidAlgebra R M) π})
      (AddMonoidAlgebra R M)) := (addMonoidAlgebra π M).completion

end ScottishTwenty.Purity.FlatAt
