module

public import LocalPerfectoid.Questions.Q27.Dominant
public import LocalPerfectoid.Questions.Q27.ChartBound
public import LocalPerfectoid.Questions.Q27.Swan

/-! # Stable uniformity of sequences converging to a scalar -/

@[expose] public section
noncomputable section
namespace ScottishTwentySeven
open TauCeti TauCeti.Huber TauCeti.Localization Topology Pointwise UniformSpace

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 300000

variable (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  (E : ℕ → Type) [∀ i, NormedCommRing (E i)] [∀ i, NormOneClass (E i)]
  [∀ i, NormedAlgebra K (E i)] [∀ i, IsUltrametricDist (E i)] [∀ i, CompleteSpace (E i)]
  [∀ i, IsTateRing (E i)] [∀ i, IsStablyUniform (E i)]

/-- The finite initial block uses stable uniformity coordinate by coordinate.
Exactly one additional estimate on the tail suffices, even when the index
at which the estimates start depends on the rational datum. -/
theorem stable (hp : ∀ i, IsPowMul (‖·‖ : E i → ℝ)) : IsStablyUniform (Seq K E) where
  isUniform_rationalLocalization P T g hT := by
    have _ := uniform K E hp
    obtain ⟨n,hn⟩ := dominant K E T g hT
    let S := Localization.Away g
    let d := P.hasDenominatorPower_of_isOpen_span T g S hT
    let _ := P.locUniformSpace T g S d
    have _ := P.isUniformAddGroup_locUniformSpace T g S d
    have _ := P.isTopologicalRing_locUniformSpace T g S d
    have _ := P.isHuberRing_locUniformSpace T g S d
    apply isUniform_completion_iff.mpr
    apply isUniform_iff.mpr
    let U := {x : S | IsPowerBounded x}
    let σ := algebraMap (Seq K E) S
    have hb (s : Finset ℕ) :
        IsBounded ((fun x : S ↦ x * σ (∑ i ∈ s, single K E i 1)) '' U) := by
      induction s using Finset.induction_on with
      | empty =>
        apply (isBounded_singleton (0 : S)).subset
        rintro _ ⟨x,_,rfl⟩
        simp
      | @insert i s hi ih =>
        have h := ScottishNine.scaled_bounded (eval K E i) (singleAdd K E i)
          (single_mul K E i) (eval_continuous K E i) (single_continuous K E i) P T g hT
        refine (h.add ih).subset ?_
        rintro _ ⟨x,hx,rfl⟩
        exact ⟨_,⟨x,hx,rfl⟩,_,⟨x,hx,rfl⟩,by simp only [Finset.sum_insert hi,map_add,mul_add]; rfl⟩
    have ht := chart_bound (mask K E n) (cut K E n) (mask_cut K E n)
      (cut_continuous K E n) P T g hT hn
    refine (ht.add (hb (Finset.range n))).subset ?_
    intro x hx
    refine ⟨_,⟨x,hx,rfl⟩,_,⟨x,hx,rfl⟩,?_⟩
    change x * σ (mask K E n) + x * σ (∑ i ∈ Finset.range n, single K E i 1) = x
    rw [←mul_add,←map_add,mask,sub_add_cancel,map_one,mul_one]

end ScottishTwentySeven
