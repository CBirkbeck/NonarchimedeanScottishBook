module

public import LocalPerfectoid.Questions.Q39.AdicFinite
public import LocalPerfectoid.Questions.Q39.Challenge
public import LocalPerfectoid.Questions.Q39.Intrinsic

/-! # The intrinsic comparison target for normed sheafy Tate pairs -/

@[expose] public section
noncomputable section
namespace ScottishBook.Question39

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum CategoryTheory TopologicalSpace Opposite
  ScottishThirtyNine.Charts
open scoped ScottishThirtyNine.Charts.Integral

variable {A : Type} [NormedCommRing A] [IsUltrametricDist A] [CompleteSpace A] [IsTateRing A]
  (S : Pair A) (P : PairOfDefinition A)
    (hP : P.ringOfDefinition ≤ S.plus) (hs : (Integral.sections P S.plus).IsSheaf)
    {R : Subring A} (hR : ∀ ⦃x⦄, x ∈ R → IsPowerBounded x) (ho : IsOpen (R : Set A))

/-- The sheaf endomorphism in the challenge is uniquely determined by
its action after inclusion into the structure sheaf. -/
theorem killed_iff (j : ℕ) :
    KilledThrough S P hP j ↔
      ∀ k : Fin j, ∃ u : S.plus, IsPseudoUniformizer (u : A) ∧
        ∀ z : Integral.H S.isRingOfIntegralElements.isPowerBounded_of_mem hP hs (k.val + 1),
          u • z = 0 := by
  have hr : ∀ ⦃x⦄, x ∈ S.plus → IsPowerBounded x := S.isRingOfIntegralElements.isPowerBounded_of_mem
  constructor
  · rintro ⟨hs', h⟩ k
    obtain ⟨u, hu, φ, hφ, hz⟩ := h k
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
    exact ⟨u, hu, hz⟩
  intro h
  refine ⟨hs, fun k ↦ ?_⟩
  obtain ⟨u, hu, hz⟩ := h k
  exact ⟨u, hu, Integral.mult hr hP hs u, Integral.mult_apply hr hP hs u, hz⟩

include hs hR ho in
theorem finite_equations (j : ℕ) :
    KilledThrough S P hP j ↔ Change.UnitFiniteEquations R j :=
  (killed_iff S P hP hs j).trans (pair_iff_unitFiniteEquations S P hP hs hR ho j)

include hs hR ho in
theorem unit_test (j : ℕ) :
    KilledThrough S P hP j ↔ Change.UnitTest R j := by
  obtain ⟨t, ht⟩ := Change.exists_pseudo ho
  exact (finite_equations S P hP hs hR ho j).trans (Change.unitFiniteEquations_iff ho ht j)

end ScottishBook.Question39
end
