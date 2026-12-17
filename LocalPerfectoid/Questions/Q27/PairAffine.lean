module

public import LocalPerfectoid.Questions.Q27.PairBound
public import TauCeti.RingTheory.Huber.Restricted.Noetherian

/-! # The pair algebra is finite over the disc -/

@[expose] public section
noncomputable section
namespace ScottishTwentySeven.Pair
open TauCeti TauCeti.Huber ScottishTwenty.Ordinary
open scoped nonZeroDivisors

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (d : K) [hd : Fact (0 < ‖d‖ ∧ ‖d‖ < 1)]

theorem principal (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] :
    IsPrincipalIdealRing (D K) := by
  have := isPrincipalIdealRing_restrictedMvPowerSeriesCompletion_one (K := K)
  exact IsPrincipalIdealRing.of_surjective _
    (restrictedMvPowerSeriesCompletionGaussEquiv (R := K) (n := 1)).surjective

theorem finite : (diag d).Finite := by
  have := principal K
  exact Double.finite (D K) (J d) (IsNoetherian.noetherian _)

theorem affinoid : IsAffinoidAlgebra K (A d) :=
  isAffinoidAlgebra_tate.of_algHom_finite (diag d) (finite d)

theorem diag_regular (x : D K) (hx : x ≠ 0) : diag d x ∈ (A d)⁰ := by
  refine mem_nonZeroDivisors_iff_left.mpr fun y hy ↦ ?_
  exact Subtype.ext (Prod.ext
    ((mul_eq_zero.mp (show x * y.val.1 = 0 from congrArg (fun t ↦ t.val.1) hy)).resolve_left hx)
    ((mul_eq_zero.mp (show x * y.val.2 = 0 from congrArg (fun t ↦ t.val.2) hy)).resolve_left hx))

theorem two_branches {B : Type} [CommRing B] (φ : A d →+* B) (q : Ideal B)
    (hne : φ (diag d (sep d)) ∉ q) :
    ∃ s : A d, φ s ∉ q ∧ ∀ a : A d, ∃ y : D K, s * a = s * diag d y := by
  by_cases hz : φ (Z d) ∈ q
  · refine ⟨diag d (sep d) - Z d,?_,?_⟩
    · rw [map_sub]
      exact fun h ↦ hne (by simpa using q.add_mem h hz)
    intro a
    refine ⟨a.val.2,Subtype.ext (Prod.ext ?_ rfl)⟩
    change (sep d-sep d) * a.val.1 = (sep d-sep d) * a.val.2
    rw [sub_self,zero_mul,zero_mul]
  refine ⟨Z d,hz,fun a ↦ ⟨a.val.1,Subtype.ext (Prod.ext rfl ?_)⟩⟩
  change (0:D K) * a.val.2 = 0 * a.val.1
  rw [zero_mul,zero_mul]

end ScottishTwentySeven.Pair
end
