module
public import LocalPerfectoid.Questions.Q20.RegionSides
public import LocalPerfectoid.Questions.Q20.RegionRestriction
public import LocalPerfectoid.Questions.Q20.LaurentExact

/-! # The global Laurent cut along a boundary circle -/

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

variable (P : PairOfDefinition A) (π : Aˣ) (d : A) (m : ℕ)

/-- The parameter d/π^m, on which the two standard Laurent domains are based. -/
def ratio := d * (↑(π^m)⁻¹ : A)

omit [IsUniformAddGroup A] [CompleteSpace A] [T0Space A] in
lemma inside_iff (v : spa (powerBoundedSubring A)) :
    v ∈ region (inner P π d m) ↔ v.val.valuation (ratio π d m) ≤ 1 := by
  rw [region,mem_inner]
  have h := pos_iff_ne_zero.mpr ((π^m).isUnit.map v.val.valuation).ne_zero
  conv_rhs => rw [←mul_le_mul_iff_left₀ h,one_mul,←map_mul,ratio,mul_assoc,Units.inv_mul,mul_one,
    Units.val_pow_eq_pow_val]

omit [IsUniformAddGroup A] [CompleteSpace A] [T0Space A] in
lemma exterior_iff (v : spa (powerBoundedSubring A)) :
    v ∈ region (outer P π d m) ↔ 1 ≤ v.val.valuation (ratio π d m) := by
  rw [region,mem_outer]
  have h := pos_iff_ne_zero.mpr ((π^m).isUnit.map v.val.valuation).ne_zero
  conv_rhs => rw [←mul_le_mul_iff_left₀ h,one_mul,←map_mul,ratio,mul_assoc,Units.inv_mul,mul_one,
    Units.val_pow_eq_pow_val]

omit [IsUniformAddGroup A] [CompleteSpace A] [T0Space A] in
lemma edge_iff (v : spa (powerBoundedSubring A)) :
    v ∈ region (edge P π d m) ↔ v.val.valuation (ratio π d m) = 1 := by
  rw [edge,region,domain_common,Set.mem_inter_iff,←region,←region,exterior_iff,inside_iff,
    le_antisymm_iff,and_comm]

omit [IsUniformAddGroup A] [CompleteSpace A] [T0Space A] in
lemma edge_inner : region (edge P π d m) ⊆ region (inner P π d m) :=
  fun _ hv ↦ (inside_iff ..).mpr ((edge_iff ..).mp hv).le

omit [IsUniformAddGroup A] [CompleteSpace A] [T0Space A] in
lemma edge_outer : region (edge P π d m) ⊆ region (outer P π d m) :=
  fun _ hv ↦ (exterior_iff ..).mpr ((edge_iff ..).mp hv).ge

theorem base_inside : Inside (ratio π d m) (sectionMap (inner P π d m)) :=
  (model _).inside _ (inside_iff P π d m)

theorem base_exterior : Exterior (ratio π d m) (sectionMap (outer P π d m)) :=
  (model _).exterior _ (exterior_iff P π d m)

theorem base_overlap : Overlap (ratio π d m) (sectionMap (edge P π d m)) :=
  (model _).overlap _ (edge_iff P π d m)

theorem base_cut [IsUniform A] :
    StrictCut (sectionMap (inner P π d m)) (sectionMap (outer P π d m))
      (res (edge_inner P π d m)) (res (edge_outer P π d m)) := by
  apply universal_cut (ratio π d m) (base_inside ..) (base_exterior ..) _
    (res_cont _) (res_cont _)
  · intro x; rw [res_apply,res_apply]
  · rw [res_sectionMap]; exact base_overlap ..

end ScottishTwenty.Shell.Regions
end
