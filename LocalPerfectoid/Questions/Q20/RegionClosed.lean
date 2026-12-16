module
public import LocalPerfectoid.Questions.Q20.RegionGauge
public import LocalPerfectoid.Questions.Q20.Applications

/-! # The canonical norm on the closed radical quotient -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell.Regions
open TauCeti TauCeti.Huber TauCeti.Huber.PairOfDefinition TauCeti.ValuationSpectrum
open ScottishNine.LaurentTree TauCeti.Perfectoid ScottishNine.Laurent
open scoped TauCeti.TopCommRingCat

set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 280000

variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [CompleteSpace A] [T2Space A] [IsTateRing A] {P : PairOfDefinition A}
    (p : ℕ) [Fact p.Prime] [IsPerfectoidTateRing p A]
    (π : Aˣ) (hπ : IsTopologicallyNilpotent (π:A)) {c : ℝ} (hc : 0 < c) (hc' : c < 1)

abbrev J (d : A) := (Ideal.span {d}).radical.closure
abbrev Z (d : A) := A ⧸ J d
abbrev z (d : A) : A →+* Z d := Ideal.Quotient.mk (J d)

variable (d : A)

omit [IsTateRing A] [CompleteSpace A] [T2Space A] [IsUniformAddGroup A] in
lemma z_zero : z d d = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
  (subset_closure (show d ∈ (Ideal.span {d}).radical from
    Ideal.le_radical (Ideal.subset_span (Set.mem_singleton d))))

include hπ in
omit [IsTateRing A] [CompleteSpace A] [T2Space A] [IsUniformAddGroup A] in
lemma z_pseudo : IsPseudoUniformizer (z d (π:A)) :=
  (isPseudoUniformizer_iff.mpr ⟨π.isUnit,hπ⟩).map (show Continuous (z d) from continuous_quot_mk)

include p in
lemma z_uniform : IsUniform (Z d) := by
  have : IsClosed (J d : Set A) := isClosed_closure
  let : UniformSpace (Z d) := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup (Z d) := isUniformAddGroup_of_addCommGroup
  have : CompleteSpace (Z d) := QuotientAddGroup.completeSpace_right A (J d).toAddSubgroup
  have : IsPerfectoidTateRing p (Z d) := perfectoid_radical_quotient p (Ideal.span {d})
  exact IsPerfectoidTateRing.isUniform p

abbrev normZ : NormedCommRing (Z d) := by
  have : IsClosed (J d : Set A) := isClosed_closure
  let := IsTopologicalAddGroup.rightUniformSpace (Z d)
  have : IsUniformAddGroup (Z d) := isUniformAddGroup_of_addCommGroup
  have := z_uniform p d
  exact normalized (z_pseudo π hπ d) hc hc'

theorem z_complete : letI := normZ p π hπ hc hc' d; CompleteSpace (Z d) :=
  QuotientAddGroup.completeSpace_right A (J d).toAddSubgroup

theorem z_perfectoid :
    letI := normZ p π hπ hc hc' d
    letI := z_complete p π hπ hc hc' d
    IsPerfectoidTateRing p (Z d) :=
  perfectoid_radical_quotient p (Ideal.span {d})

theorem z_pow : letI := normZ p π hπ hc hc' d; IsPowMul (‖·‖ : Z d → ℝ) := by
  let := normZ p π hπ hc hc' d
  have := z_uniform p d
  exact normalized_pow (z_pseudo π hπ d) hc hc'

theorem z_ultra : letI := normZ p π hπ hc hc' d; IsUltrametricDist (Z d) := by
  let := normZ p π hπ hc hc' d
  have := z_uniform p d
  exact normalized_ultra (z_pseudo π hπ d) hc hc'

def z_scale : letI := normZ p π hπ hc hc' d; Scale (Z d) c := by
  letI := normZ p π hπ hc hc' d
  have := z_uniform p d
  exact normalized_scale (z_pseudo π hπ d) hc hc'

end ScottishTwenty.Shell.Regions
end
