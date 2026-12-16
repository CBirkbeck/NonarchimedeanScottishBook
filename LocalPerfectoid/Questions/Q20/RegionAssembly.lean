module
public import LocalPerfectoid.Questions.Q20.RegionClosed
public import LocalPerfectoid.Questions.Q20.RegionParts
public import LocalPerfectoid.Questions.Q20.ShellDetect

/-! # Normalized global norm and detection on the canonical shell family -/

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
    {c : ℝ} (hc : 0 < c) (hc' : c < 1)

variable (P : PairOfDefinition A) (π : Aˣ) (d : A) (n : ℕ → ℕ)
    (hπ : IsTopologicallyNilpotent (π:A)) (hn : Monotone n)


abbrev normA (p : ℕ) [Fact p.Prime] [IsPerfectoidTateRing p A]
    (π : Aˣ) (hπ : IsTopologicallyNilpotent (π:A)) {c : ℝ} (hc : 0 < c) (hc' : c < 1) :
    NormedCommRing A :=
  letI : IsUniform A := IsPerfectoidTateRing.isUniform p
  normalized (isPseudoUniformizer_iff.mpr ⟨π.isUnit,hπ⟩) hc hc'

theorem detect_norm (ht : Filter.Tendsto n Filter.atTop Filter.atTop) :
    letI := normA p π hπ hc hc'
    letI := normZ p π hπ hc hc' d
    letI := normE p hc hc' P π d n hπ
    DetectsNorm (a P π d n) (z d) := by
  have : IsUniform A := IsPerfectoidTateRing.isUniform p
  let := normA p π hπ hc hc'
  let := normZ p π hπ hc hc' d
  let := normE p hc hc' P π d n hπ
  have hu := isPseudoUniformizer_iff.mpr ⟨π.isUnit,hπ⟩
  exact detectsNorm_of_powerBounded (a P π d n) (z d) (normalized_scale hu hc hc')
    (fun i ↦ gauge_scale p π hπ hc hc' _ (annulus_open P π d n i)) (z_scale p π hπ hc hc' d)
    hc hc' (normalized_pow hu hc hc') (fun i ↦ gauge_pow p π hπ hc hc' _ (annulus_open P π d n i))
    (z_pow p π hπ hc hc' d) (fun _ ↦ rfl) rfl (fun i ↦ sectionMap_continuous _)
    continuous_quot_mk (detect P π d hπ ht)

theorem boundary_exists (i : ℕ) :
    letI := normZ p π hπ hc hc' d
    letI := normV p hc hc' P π d n hπ
    ∃ b : V P π d n i →+* Z d, b.comp (sectionMap (inner P π d (n i))) = z d ∧
      ∀ v, ‖b v‖ ≤ ‖v‖ := by
  let := normZ p π hπ hc hc' d
  let := normV p hc hc' P π d n hπ
  have := z_complete p π hπ hc hc' d
  have hz : Continuous (z d) := continuous_quot_mk
  have hz' : IsPowerBounded (z d (ratio π d (n i))) := by
    rw [ratio,map_mul,z_zero,zero_mul]
    exact isPowerBounded_zero
  obtain ⟨b,⟨hb,he⟩,_⟩ := (base_inside P π d (n i)).2.2 (Z d) (z d) hz hz'
  have := sections_uniform p _ (inner_open P π d (n i))
  have := z_uniform p d
  exact ⟨b,he,normalized_le (section_pseudo π hπ (inner P π d (n i))) (z_pseudo π hπ d)
    hc hc' b hb (DFunLike.congr_fun he _)⟩

end ScottishTwenty.Shell.Regions
end
