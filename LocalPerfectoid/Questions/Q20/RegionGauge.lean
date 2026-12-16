module
public import LocalPerfectoid.Questions.Q20.RegionPerfectoid
public import LocalPerfectoid.Questions.Q20.RegionRestriction
public import LocalPerfectoid.Questions.Q20.NormTransfer

/-! # Canonical normalized norms and contractive restrictions -/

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

omit [IsTateRing A] in
include hπ in
/-- The chosen unit on every rational model. -/
theorem section_pseudo (M : P.Presentation) : IsPseudoUniformizer (sectionMap M (π:A)) :=
  (isPseudoUniformizer_iff.mpr ⟨π.isUnit,hπ⟩).map (sectionMap_continuous M)

abbrev gauge (M : P.Presentation) (hM : Admissible M) : NormedCommRing (sections M) :=
  letI := sections_uniform p M hM
  normalized (section_pseudo π hπ M) hc hc'

theorem gauge_pow (M : P.Presentation) (hM : Admissible M) :
    letI := gauge p π hπ hc hc' M hM
    IsPowMul (‖·‖ : sections M → ℝ) := by
  have := sections_uniform p M hM
  exact normalized_pow (section_pseudo π hπ M) hc hc'

theorem gauge_ultra (M : P.Presentation) (hM : Admissible M) :
    letI := gauge p π hπ hc hc' M hM
    IsUltrametricDist (sections M) := by
  have := sections_uniform p M hM
  exact normalized_ultra (section_pseudo π hπ M) hc hc'

def gauge_scale (M : P.Presentation) (hM : Admissible M) :
    letI := gauge p π hπ hc hc' M hM
    Scale (sections M) c := by
  have := sections_uniform p M hM
  exact normalized_scale (section_pseudo π hπ M) hc hc'

theorem res_le {M N : P.Presentation} (hM : Admissible M) (hN : Admissible N)
    (h : region N ⊆ region M) :
    letI := gauge p π hπ hc hc' M hM
    letI := gauge p π hπ hc hc' N hN
    ∀ x, ‖res h x‖ ≤ ‖x‖ := by
  have := sections_uniform p M hM
  have := sections_uniform p N hN
  exact normalized_le (section_pseudo π hπ M) (section_pseudo π hπ N) hc hc'
    (res h) (res_cont h) (res_apply h _)

end ScottishTwenty.Shell.Regions
end
