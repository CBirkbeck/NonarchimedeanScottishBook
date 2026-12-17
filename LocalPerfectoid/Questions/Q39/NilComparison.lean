module
public import LocalPerfectoid.Questions.Q39.ReduceEquations
public import LocalPerfectoid.Questions.Q39.ReducedPair

/-! # Invariance of bounded integral cohomology under nil thickenings -/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts.Reduction
open TauCeti TauCeti.Huber

variable {B : Type} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsTateRing B]
    [IsNoetherianRing B] (I : Ideal B) (hI : I ≤ nilradical B)

include hI in
theorem finite_quotient (j : ℕ) :
    Change.UnitFiniteEquations (powerBoundedSubring B) j ↔
      Change.UnitFiniteEquations (powerBoundedSubring (B ⧸ I)) j := by
  obtain ⟨φ, hs, hφ⟩ := pair_surjective I hI
  have hn := fun a ha ↦ (nil_kernel I hI a ha).1
  have hk := fun a ha ↦ (nil_kernel I hI a ha).2
  have ho := isOpen_powerBoundedSubring B
  exact ⟨descend _ Ideal.Quotient.mk_surjective hn φ hφ hs ho hk,
    ascend_finite _ Ideal.Quotient.mk_surjective hn φ hφ hs ho hk⟩

include hI in
theorem simultaneous_of_quotient {j : ℕ}
    (h : Change.UnitEquations (powerBoundedSubring (B ⧸ I)) j) :
    Change.UnitEquations (powerBoundedSubring B) j := by
  obtain ⟨φ, hs, hφ⟩ := pair_surjective I hI
  exact ascend _ Ideal.Quotient.mk_surjective (fun a ha ↦ (nil_kernel I hI a ha).1)
    φ hφ hs (isOpen_powerBoundedSubring B) (fun a ha ↦ (nil_kernel I hI a ha).2) h

end ScottishThirtyNine.Charts.Reduction

namespace ScottishBook.Question39
open TauCeti TauCeti.Huber ScottishThirtyNine.Charts
open scoped ScottishThirtyNine.Charts.Integral

variable {B : Type} [NormedCommRing B] [IsUltrametricDist B] [CompleteSpace B]
    [IsTateRing B] [IsNoetherianRing B] (I : Ideal B) (hI : I ≤ nilradical B)
    [IsClosed (I : Set B)] [IsTateRing (B ⧸ I)]
    (X : Pair B) (P : PairOfDefinition B) (hP : P.ringOfDefinition ≤ X.plus)
    (Y : Pair (B ⧸ I)) (Q : PairOfDefinition (B ⧸ I)) (hQ : Q.ringOfDefinition ≤ Y.plus)

include hI in
/-- Bounded annihilation in a range of degrees is unchanged by killing
a closed nil ideal. The two rings of integral elements are unrelated. -/
theorem killed_iff_quotient (hx : (Integral.sections P X.plus).IsSheaf)
    (hy : (Integral.sections Q Y.plus).IsSheaf) (j : ℕ) :
    KilledThrough X P hP j ↔ KilledThrough Y Q hQ j := by
  have hr := isRingOfIntegralElements_powerBoundedSubring B
  have hs := isRingOfIntegralElements_powerBoundedSubring (B ⧸ I)
  rw [finite_equations X P hP hx hr.isPowerBounded_of_mem hr.isOpen,
    finite_equations Y Q hQ hy hs.isPowerBounded_of_mem hs.isOpen]
  exact Reduction.finite_quotient I hI j

end ScottishBook.Question39
end
