module
public import LocalPerfectoid.Questions.Q20.RegionModel
public import LocalPerfectoid.Questions.Q20.LaurentUniversal

/-! # Universal comparison for a Laurent cut -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell.Regions
open TauCeti TauCeti.Huber TauCeti.Huber.PairOfDefinition TauCeti.ValuationSpectrum
open ScottishNine.LaurentTree ScottishNine.Branch CategoryTheory Filter Topology
open scoped TauCeti.TopCommRingCat

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 260000

variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [IsTateRing A]

variable {B : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [CompleteSpace B] [T2Space B] [IsTateRing B]
    {U : Set (spa (powerBoundedSubring A))} {j : A →+* B}

omit [IsUniformAddGroup A] [IsUniformAddGroup B] [CompleteSpace B] [T2Space B] in
lemma pb_iff (hc : Continuous j) (f : A) :
    IsPowerBounded (j f) ↔
      ∀ y : spa (powerBoundedSubring B), (pull hc y).val.valuation f ≤ 1 := by
  have h (y : spa (powerBoundedSubring B)) :
      (pull hc y).val.valuation f ≤ 1 ↔ y.val.toValuativeRel.vle (j f) 1 := by
    rw [←map_one (pull hc y).val.valuation,valuation_le_iff,pull_val,comap_vle,map_one]
  simp only [h]
  constructor
  · exact fun hf y ↦ ((mem_spa_iff _ _).mp y.property).2 _ (mem_powerBoundedSubring.mpr hf)
  exact fun hf ↦ mem_powerBoundedSubring.mp
    (mem_of_forall_vle_one (isOpen_powerBoundedSubring B) fun y hy ↦ hf ⟨y,hy⟩)

omit [IsUniformAddGroup A] in
lemma outside_iff (hc : Continuous j) (f : A) :
    Outside (j f) ↔
      ∀ y : spa (powerBoundedSubring B), 1 ≤ (pull hc y).val.valuation f := by
  constructor
  · rintro ⟨a,he,hb⟩ y
    have e : j 1 = j f * a := (map_one j).trans he.symm
    simpa only [map_one] using pull_le hc (a := 1) (b := f) ⟨a,hb,e⟩ y
  intro h
  have hk : ∀ y : spa (powerBoundedSubring B), comap j y.val ∈
      rationalSubset (powerBoundedSubring A) {1} f := by
    intro y
    rw [mem_rationalSubset_iff]
    refine ⟨(pull hc y).property,?_,?_⟩
    · intro t ht
      rw [Finset.mem_singleton.mp ht,←valuation_le_iff,map_one]
      exact h y
    · rw [←valuation_le_iff,map_zero]
      have hpos := pos_iff_ne_zero.mpr ((show IsUnit (1:A) from isUnit_one).map (pull hc y).val.valuation).ne_zero
      rw [map_one] at hpos
      exact not_le_of_gt (hpos.trans_le (h y))
  obtain ⟨hu,hb⟩ := realize hk
  refine ⟨_,hu.mul_val_inv,?_⟩
  simpa only [map_one,one_mul] using hb 1 (Finset.mem_singleton_self _)

omit [IsUniformAddGroup A] [IsUniformAddGroup B] [CompleteSpace B] [T2Space B] in
theorem Model.inside (m : Model U j) (f : A)
    (h : ∀ x, x ∈ U ↔ x.val.valuation f ≤ 1) : Inside f j := by
  refine ⟨m.cont,(pb_iff m.cont f).mpr (fun y ↦ (h _).mp (m.image y)),?_⟩
  intro R _ _ _ _ _ _ _ ρ hc hb
  exact m.extend R ρ hc fun y ↦ (h _).mpr ((pb_iff hc f).mp hb y)

omit [IsUniformAddGroup A] in
theorem Model.exterior (m : Model U j) (f : A)
    (h : ∀ x, x ∈ U ↔ 1 ≤ x.val.valuation f) : Exterior f j := by
  refine ⟨m.cont,(outside_iff m.cont f).mpr (fun y ↦ (h _).mp (m.image y)),?_⟩
  intro R _ _ _ _ _ _ _ ρ hc hb
  exact m.extend R ρ hc fun y ↦ (h _).mpr ((outside_iff hc f).mp hb y)

omit [IsUniformAddGroup A] in
theorem Model.overlap (m : Model U j) (f : A)
    (h : ∀ x, x ∈ U ↔ x.val.valuation f = 1) : Overlap f j := by
  refine ⟨m.cont,(pb_iff m.cont f).mpr (fun y ↦ ((h _).mp (m.image y)).le),
    (outside_iff m.cont f).mpr (fun y ↦ ((h _).mp (m.image y)).ge),?_⟩
  intro R _ _ _ _ _ _ _ ρ hc hb ho
  exact m.extend R ρ hc fun y ↦ (h _).mpr
    (le_antisymm ((pb_iff hc f).mp hb y) ((outside_iff hc f).mp ho y))

end ScottishTwenty.Shell.Regions
end
