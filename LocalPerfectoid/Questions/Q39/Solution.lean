module

public import LocalPerfectoid.Questions.Q39.Equations
public import LocalPerfectoid.Questions.Q39.Center
public import LocalPerfectoid.Questions.Q39.GlobalSections
public import LocalPerfectoid.Questions.Q39.Pullback
public import LocalPerfectoid.Questions.Q39.Limit
public import LocalPerfectoid.Questions.Q39.Stalk
public import LocalPerfectoid.Questions.Q39.StalkLimit
public import LocalPerfectoid.Questions.Q39.DegreeZero
public import LocalPerfectoid.Questions.Q39.Bockstein
public import LocalPerfectoid.Questions.Q39.Projections
public import LocalPerfectoid.Questions.Q39.SpecialFibre
public import LocalPerfectoid.Questions.Q39.LimitCohomology
public import LocalPerfectoid.Questions.Q39.Modulo
public import LocalPerfectoid.Questions.Q39.PairTest
public import LocalPerfectoid.Questions.Q39.ThickComparison
public import LocalPerfectoid.Questions.Q39.ArrayTest
public import LocalPerfectoid.Questions.Q39.Divide
public import LocalPerfectoid.Questions.Q39.ZeroCoh
public import LocalPerfectoid.Questions.Q39.ZeroExtend
public import LocalPerfectoid.Questions.Q39.AffinoidCriterion
public import LocalPerfectoid.Questions.Q39.PlusStep
public import LocalPerfectoid.Questions.Q39.Intrinsic
public import LocalPerfectoid.Questions.Q39.ModelIso
public import LocalPerfectoid.Questions.Q39.UnitTestIso
public import LocalPerfectoid.Questions.Q39.GermMap
public import LocalPerfectoid.Questions.Q39.Challenge
public import LocalPerfectoid.Questions.Q39.ProductRefinement

public section
namespace ScottishBook.Question39

theorem solution : Statement := by
  intro R _ ι _ _ _ _ H _ _ _ F _ a
  exact ScottishThirtyNine.finite_refinement_iff F a

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum CategoryTheory TopologicalSpace Opposite
  ScottishThirtyNine.Charts
open scoped ScottishThirtyNine.Charts.Integral

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    [IsHuberRing A] (hA : IsAffinoidAlgebra K A)
    (S : Pair A) (P : PairOfDefinition A) (hP : P.ringOfDefinition ≤ S.plus)

include hA in
/-- The explicit test on the abstract ring. -/
theorem ring_criterion (j : ℕ) :
    KilledThrough S P hP j ↔ Intrinsic.Criterion A j := by
  have hr : ∀ ⦃x⦄, x ∈ S.plus → IsPowerBounded x := S.isRingOfIntegralElements.isPowerBounded_of_mem
  let hs := Intrinsic.sheafy hA S P hP
  rw [← Intrinsic.bounded_iff hA S P hP j]
  constructor
  · rintro ⟨hs',h⟩ k
    obtain ⟨u,hu,φ,hφ,hz⟩ := h k
    have e : φ = Integral.mult hr hP hs u := by
      apply Sheaf.hom_ext
      apply NatTrans.ext
      apply funext
      rintro ⟨U⟩
      apply AddCommGrpCat.hom_ext
      apply AddMonoidHom.ext
      intro z
      exact Integral.incl_inj hr hP U ((hφ U z).trans (Integral.mult_apply hr hP hs u U z).symm)
    subst φ
    exact ⟨u,hu,hz⟩
  intro h
  refine ⟨hs,fun k ↦ ?_⟩
  obtain ⟨u,hu,hz⟩ := h k
  exact ⟨u,hu,Integral.mult hr hP hs u,Integral.mult_apply hr hP hs u,hz⟩

/-- Even a ring equivalence changing the field of scalars preserves the test. -/
theorem criterion_congr {B C : Type} [CommRing B] [CommRing C] (e : B ≃+* C) (j : ℕ) :
    Intrinsic.Criterion B j ↔ Intrinsic.Criterion C j := by
  constructor
  · rintro ⟨R,hr,ht⟩
    exact ⟨_,hr.map e,(Change.unitTest_iso e R j).mp ht⟩
  rintro ⟨R,hr,ht⟩
  exact ⟨_,hr.map e.symm,(Change.unitTest_iso e.symm R j).mp ht⟩

theorem intrinsic : IntrinsicStatement := by
  refine ⟨Intrinsic.Criterion,fun e j ↦ criterion_congr e j,?_⟩
  intro K _ _ _ A _ _ _ _ _ hA S P hP j
  exact ring_criterion hA S P hP j

end ScottishBook.Question39
