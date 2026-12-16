module
public import LocalPerfectoid.Questions.Q20.RegionTower

/-! # Each new shell is one side of a Laurent cut of the next prefix -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell.Regions
open TauCeti TauCeti.Huber TauCeti.Huber.PairOfDefinition TauCeti.ValuationSpectrum
open ScottishNine.LaurentTree ScottishNine.Branch CategoryTheory Filter Topology
open scoped TauCeti.TopCommRingCat

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 260000

variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [CompleteSpace A] [T0Space A] [IsTateRing A] {P : PairOfDefinition A}

open ScottishNine.Laurent

variable (P : PairOfDefinition A) (π : Aˣ) (d : A) (n : ℕ → ℕ)
  (hπ : IsTopologicallyNilpotent (π:A)) (hn : Monotone n) (i : ℕ)

abbrev nextMap := sectionMap (outer P π d (n (i+1)))
abbrev nextRatio := nextMap P π d n i (ratio π d (n i))

theorem step_inside : Inside (nextRatio P π d n i)
    (res (annulus_outer P π d n (i+1))) := by
  apply (res_model _ (pull (sectionMap_continuous _) ⁻¹' region _) (fun _ ↦ Iff.rfl)).inside
  intro v
  rw [Set.mem_preimage,annulus,region,domain_common,Set.mem_inter_iff,
    and_iff_right ((model _).image v)]
  rw [←region,inside_iff]
  have h := sectionMap_continuous (outer P π d (n (i+1)))
  rw [←map_one (pull h v).val.valuation,valuation_le_iff,pull_val,comap_vle,map_one,
    ←valuation_le_iff,map_one]

include hπ hn in
theorem step_exterior : Exterior (nextRatio P π d n i)
    (res (outer_mono P π d n hπ hn (Nat.le_succ i))) := by
  apply (res_model _ (pull (sectionMap_continuous _) ⁻¹' region _) (fun _ ↦ Iff.rfl)).exterior
  intro v
  rw [Set.mem_preimage,exterior_iff]
  have h := sectionMap_continuous (outer P π d (n (i+1)))
  rw [←map_one (pull h v).val.valuation,valuation_le_iff,pull_val,comap_vle,map_one,
    ←valuation_le_iff,map_one]

include hπ hn in
theorem step_overlap : Overlap (nextRatio P π d n i)
    ((res (right P π d n hπ hn i)).comp (res (annulus_outer P π d n (i+1)))) := by
  rw [res_comp]
  apply (res_model _ (pull (sectionMap_continuous _) ⁻¹' region _) (fun _ ↦ Iff.rfl)).overlap
  intro v
  rw [Set.mem_preimage,edge_iff,le_antisymm_iff]
  have h := sectionMap_continuous (outer P π d (n (i+1)))
  rw [←map_one (pull h v).val.valuation,valuation_le_iff,valuation_le_iff,pull_val,
    comap_vle,comap_vle,map_one,←valuation_le_iff,←valuation_le_iff,map_one,←le_antisymm_iff]

include hπ hn in
theorem step_cut [IsUniform (sections (outer P π d (n (i+1))))] :
    StrictCut (res (annulus_outer P π d n (i+1)))
      (res (outer_mono P π d n hπ hn (Nat.le_succ i)))
      (res (right P π d n hπ hn i)) (res (edge_outer P π d (n i))) := by
  apply universal_cut (nextRatio P π d n i) (step_inside ..) (step_exterior P π d n hπ hn i)
    (step_overlap P π d n hπ hn i) (res_cont _) (res_cont _)
  intro x
  rw [←RingHom.comp_apply,←RingHom.comp_apply,res_comp,res_comp]

end ScottishTwenty.Shell.Regions
end
