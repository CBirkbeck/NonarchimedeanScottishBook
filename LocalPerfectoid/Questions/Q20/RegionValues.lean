module
public import LocalPerfectoid.Questions.Q20.RegionCuts

/-! # Invertibility and decay of the defining function on actual shells -/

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

open Filter Topology

lemma outer_unit (m : ℕ) : IsUnit (sectionMap (outer P π d m) d) := by
  obtain ⟨y,hy,-⟩ := (base_exterior P π d m).2.1
  rw [ratio,map_mul,mul_assoc] at hy
  exact IsUnit.of_mul_eq_one _ hy

lemma annulus_unit (i : ℕ) : IsUnit (a P π d n i d) := by
  have h := (outer_unit P π d (n i)).map (res (annulus_outer P π d n i))
  rwa [res_apply] at h

lemma edge_unit (m : ℕ) : IsUnit (sectionMap (edge P π d m) d) := by
  have h := (outer_unit P π d m).map (res (edge_outer P π d m))
  rwa [res_apply] at h

section
variable {B : Type} [NormedCommRing B] (f : A →+* B)
  (v : Scale B c) (hB : IsPowMul (‖·‖ : B → ℝ)) (hf : f (π:A) = (v.u:B))

include hc hc' hB hf in
omit [IsTateRing A] [IsTopologicalRing A] [CompleteSpace A] [T2Space A]
    [IsUniformAddGroup A] [UniformSpace A] in
lemma ratio_bound (m : ℕ) (hb : IsPowerBounded (f (ratio π d m))) : ‖f d‖ ≤ c^m := by
  have he : (↑(v.u^(m:ℤ)):B)*f (ratio π d m) = f d := by
    rw [zpow_natCast,Units.val_pow_eq_pow_val,←hf,←map_pow,←map_mul,ratio,
      ←Units.val_pow_eq_pow_val,mul_comm, mul_assoc,Units.inv_mul,mul_one]
  rw [←he,v.scale_mul hc hB,zpow_natCast]
  exact mul_le_of_le_one_right (pow_nonneg hc.le _)
    (((v.pseudo hc').isPowerBounded_iff_norm_le_one hB).mp hb)

include hc hc' hB hf in
omit [IsTateRing A] [IsTopologicalRing A] [CompleteSpace A] [T2Space A]
    [IsUniformAddGroup A] [UniformSpace A] in
lemma ratio_inv (m : ℕ) (ho : Outside (f (ratio π d m))) :
    ∃ y : B, f d * y = 1 ∧ ‖y‖ ≤ (c^m)⁻¹ := by
  obtain ⟨y,hy,hy'⟩ := ho
  have h : Units.map f.toMonoidHom π = v.u := Units.ext hf
  have he : f (↑(π^m)⁻¹:A) = (↑(v.u^(-(m:ℤ))):B) := by
    change (↑(Units.map f.toMonoidHom (π^m)⁻¹) : B) = _
    rw [map_inv,map_pow,h,zpow_neg,zpow_natCast]
  rw [ratio,map_mul,he,mul_assoc] at hy
  refine ⟨_,hy,?_⟩
  rw [v.scale_mul hc hB,zpow_neg,zpow_natCast]
  exact mul_le_of_le_one_right (inv_nonneg.mpr (pow_nonneg hc.le _))
    (((v.pseudo hc').isPowerBounded_iff_norm_le_one hB).mp hy')

end

lemma edge_bound (i : ℕ) :
    letI := normF p hc hc' P π d n hπ
    ‖sectionMap (edge P π d (n i)) d‖ ≤ c^(n i) := by
  let := normF p hc hc' P π d n hπ
  exact ratio_bound hc hc' π d _ (gauge_scale p π hπ hc hc' _ (edge_open P π d (n i)))
    (gauge_pow p π hπ hc hc' _ (edge_open P π d (n i))) rfl _ (base_overlap P π d (n i)).2.1

lemma edge_inv (i : ℕ) :
    letI := normF p hc hc' P π d n hπ
    ∃ y : F P π d n i, sectionMap (edge P π d (n i)) d * y = 1 ∧ ‖y‖ ≤ (c^(n i))⁻¹ := by
  let := normF p hc hc' P π d n hπ
  exact ratio_inv hc hc' π d _ (gauge_scale p π hπ hc hc' _ (edge_open P π d (n i)))
    (gauge_pow p π hπ hc hc' _ (edge_open P π d (n i))) rfl _ (base_overlap P π d (n i)).2.2.1

lemma annulus_bound (i : ℕ) :
    letI := normE p hc hc' P π d n hπ
    ‖a P π d n (i+1) d‖ ≤ c^(n i) := by
  let := normE p hc hc' P π d n hπ
  have h := (base_inside P π d (n i)).2.1.map_of_isTateRing
    (res_cont (annulus_inner P π d n i)).continuousAt
  rw [res_apply] at h
  exact ratio_bound hc hc' π d (a P π d n (i+1))
    (gauge_scale p π hπ hc hc' _ (annulus_open P π d n (i+1)))
    (gauge_pow p π hπ hc hc' _ (annulus_open P π d n (i+1))) rfl _ h

theorem annulus_tendsto (ht : Tendsto n atTop atTop) :
    letI := normE p hc hc' P π d n hπ
    Tendsto (fun i ↦ ‖a P π d n i d‖) atTop (𝓝 0) := by
  let := normE p hc hc' P π d n hπ
  apply (tendsto_add_atTop_iff_nat 1).mp
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (annulus_bound p hc hc' P π d n hπ)
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hc.le hc').comp ht)

end ScottishTwenty.Shell.Regions
end
