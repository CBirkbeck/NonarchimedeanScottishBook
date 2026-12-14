module

public import LocalPerfectoid.Questions.Q05.FiveQuestion
public import LocalPerfectoid.Questions.Q05.FiveAnalytic
public import LocalPerfectoid.Questions.Q05.FiveCompleted
public import LocalPerfectoid.Questions.Q05.FiveProduct
public import LocalPerfectoid.Questions.Q05.FiveNegativeTate
public import LocalPerfectoid.Questions.Q05.FiveTransport
public import LocalPerfectoid.Questions.Q05.FiveTensor

@[expose] public section

/-! # Problem 5. A nonuniform rational chart after Witt vector extension -/

open scoped TensorProduct ScottishBookTame.Model
open TauCeti.Huber TauCeti.Perfectoid ScottishBookQuestions UniformSpace
namespace ScottishFive

variable (p : ℕ) [Fact p.Prime]

/-- The failure occurs in the actual completed tensor product. -/
theorem fails_hansen {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [IsTateRing R] [CharP R p] (S : Pair R)
    (e : S.plus ≃+* (ℕ → coeffPlus (ScottishBookTame.Model.K p))) :
    letI := TateModel.padicAlgebra p (BranchBase iterPoly)
    letI := TateModel.continuousSMul_padicAlgebra p (BranchBase iterPoly)
    ¬ IsStablyUniform (hansenRing p (branchAlgebra p) S) := by
  let _ := TateModel.padicAlgebra p (BranchBase iterPoly)
  have _ := TateModel.continuousSMul_padicAlgebra p (BranchBase iterPoly)
  let _ := (scalars5 p (branchAlgebra p)).toAlgebra
  let _ := (wittScalars5 p S).toAlgebra
  obtain ⟨d⟩ := completed_tensor_equiv p (WittVector p S.plus) (branchIntegralEquiv p)
  let u := TateModel.completedEquiv p _ (extended_nonZeroDivisors p e) d
  intro hs
  exact extended_not_stablyUniform p e
    ((isStablyUniform_iff_of_ringEquiv u.toAlgEquiv.toRingEquiv u.continuous
      u.symm.continuous).mpr hs)

/-- The negative example can be taken complete Hausdorff on both sides. -/
theorem complete_example :
    ∃ (A : Type) (_ : CommRing A) (_ : UniformSpace A) (_ : IsUniformAddGroup A)
      (_ : IsTopologicalRing A) (_ : IsTateRing A) (_ : CompleteSpace A) (_ : T2Space A)
      (_ : Algebra ℚ_[p] A) (_ : ContinuousSMul ℚ_[p] A)
      (R : Type) (_ : CommRing R) (_ : UniformSpace R) (_ : IsUniformAddGroup R)
      (_ : IsTopologicalRing R) (_ : IsTateRing R) (_ : CompleteSpace R) (_ : T2Space R)
      (_ : CharP R p) (S : Pair R),
      IsStablyUniform A ∧ IsPerfectoidTateRing p R ∧ ¬ IsStablyUniform (hansenRing p A S) := by
  obtain ⟨R,cr,ur,gr,tr,tar,cor,t2r,hchar,hperfect,S,⟨e⟩⟩ := exists_product_pair p
  exact ⟨branchAlgebra p,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,TateModel.padicAlgebra p (BranchBase iterPoly),
    TateModel.continuousSMul_padicAlgebra p (BranchBase iterPoly),
    R,cr,ur,gr,tr,tar,cor,t2r,hchar,S,branch_stable p,hperfect,fails_hansen p S e⟩

end ScottishFive

/-- Hansen's proposed preservation of stable uniformity fails at every prime. -/
theorem LocalPerfectoid.ScottishBook.problem5 (p : ℕ) [Fact p.Prime] : ¬ Question5 p := by
  obtain ⟨A,_,_,_,_,_,_,_,_,_,R,_,_,_,_,_,_,_,_,S,ha,hr,h⟩ := ScottishFive.complete_example p
  exact fun H => h (H A S)
