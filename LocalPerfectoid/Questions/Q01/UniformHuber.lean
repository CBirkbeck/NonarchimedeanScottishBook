module

public import LocalPerfectoid.Questions.Q01.UniformMain
public import TauCeti.RingTheory.Huber.Normed

public section

namespace LocalPerfectoid.ScottishBook

open TauCeti.Huber Filter Topology ScottishBookUniform

variable {A : Type*} [NormedCommRing A]

private theorem powerBounded_of_smoothing_lt_one (x : A)
    (h : (normRingSeminorm A).smoothing x < 1) : IsPowerBounded x := by
  rw [RingSeminorm.smoothing_apply] at h
  obtain ⟨n, hn, hn'⟩ :=
    (((normRingSeminorm A).tendsto_smoothingFun x).eventually_lt_const h |>.and
      (eventually_gt_atTop 0)).exists
  apply IsPowerBounded.of_pow hn'.ne'
  apply IsPowerBounded.of_norm_le_one
  by_contra! ht
  exact hn.not_ge (Real.one_le_rpow ht.le (by positivity))

/-- The boundedness of the power-bounded elements suffices to produce the
power-multiplicative norm used in the Scottish Book formulation. -/
theorem exists_powMul_of_huber_uniform (hA : IsField A) (hU : IsUniform A) :
    ∃ M : RingNorm A, IsPowMul M ∧
      (inferInstance : TopologicalSpace A) = normTopology M := by
  classical
  let N := normRingNorm A
  have he : (inferInstance : TopologicalSpace A) = normTopology N := by
    have hm : (inferInstance : MetricSpace A) = N.toNormedRing.toMetricSpace := by
      apply MetricSpace.ext
      refine congrArg (@Dist.mk A) (funext fun x => funext fun y => ?_)
      change dist x y = ‖-x + y‖
      rw [dist_comm, dist_eq_norm, sub_eq_neg_add]
    exact congrArg (fun m : MetricSpace A => m.toUniformSpace.toTopologicalSpace) hm
  by_cases hd : DiscreteTopology A
  · let _ := hA.toField
    obtain ⟨δ, hδ, ho⟩ := Metric.isOpen_singleton_iff.mp
      (discreteTopology_iff_isOpen_singleton_zero.mp hd)
    let v := (1 : MulRingNorm A)
    refine ⟨v.toRingNorm, IsPowMul.ofHom v,
      he.trans ((ringNorm_topology_eq_iff _ _).mpr ⟨?_, ?_⟩)⟩
    · intro ε hε
      refine ⟨δ, hδ, fun x hx => ?_⟩
      rwa [ho x (by rw [dist_zero_right]; exact hx), map_zero]
    · intro ε hε
      refine ⟨1, zero_lt_one, fun x hx => ?_⟩
      by_cases hx' : x = 0
      · rwa [hx', map_zero]
      · change (1 : MulRingNorm A) x < 1 at hx
        simp [MulRingNorm.apply_one, hx'] at hx
  let _ := hA.nontrivial
  let S := normRingSeminorm A
  have hS : S ≠ 0 :=
    RingSeminorm.ne_zero_iff.mpr ⟨1, norm_ne_zero_iff.mpr (one_ne_zero : (1 : A) ≠ 0)⟩
  have hpos : ∀ x : A, S.smoothing x = 0 → x = 0 := by
    intro x hx
    by_contra hne
    obtain ⟨y, hy⟩ := hA.mul_inv_cancel hne
    have hle := map_mul_le_mul S.smoothing x y
    rw [hy, RingSeminorm.smoothing_one_eq_one hS, hx, zero_mul] at hle
    exact one_pos.not_ge hle
  let M : RingNorm A := ⟨S.smoothing, hpos⟩
  refine ⟨M, S.isPowMul_smoothing, he.trans ((ringNorm_topology_eq_iff _ _).mpr ⟨?_, ?_⟩)⟩
  · exact fun ε hε => ⟨ε, hε, fun x hx => (S.smoothing_le_self x).trans_lt hx⟩
  · intro ε hε
    obtain ⟨V, hV, hb⟩ := TauCeti.Huber.isBounded_iff.mp (isUniform_iff.mp hU) _
      (Metric.ball_mem_nhds (0 : A) hε)
    have hv : ∃ w ∈ V, w ≠ (0 : A) := by
      by_contra! h
      apply hd
      apply discreteTopology_iff_isOpen_singleton_zero.mpr
      apply isOpen_iff_mem_nhds.mpr
      rintro x (rfl : x = 0)
      exact mem_of_superset hV (fun w hw => h w hw)
    obtain ⟨w, hw, hw'⟩ := hv
    obtain ⟨b, hb'⟩ := hA.mul_inv_cancel hw'
    have hb0 : 0 < M b := by
      have hne : b ≠ 0 := by
        intro hb0
        rw [hb0, mul_zero] at hb'
        exact zero_ne_one hb'
      exact lt_of_le_of_ne (apply_nonneg _ _) (fun e => hne (hpos b e.symm))
    refine ⟨(M b)⁻¹, inv_pos.mpr hb0, fun x hx => ?_⟩
    have hbx : M (b * x) < 1 := by
      refine (map_mul_le_mul M _ _).trans_lt ((mul_lt_mul_of_pos_left hx hb0).trans_eq ?_)
      exact mul_inv_cancel₀ hb0.ne'
    have hsmall := hb (Set.mul_mem_mul hw (powerBounded_of_smoothing_lt_one _ hbx))
    rw [← mul_assoc, hb', one_mul, Metric.mem_ball, dist_zero_right] at hsmall
    exact hsmall

/-- Problem 1, stated with uniformity defined as boundedness of the
power-bounded elements. -/
theorem problem1_huber (A : Type*) [NormedCommRing A] [CompleteSpace A]
    [IsUltrametricDist A] (hA : IsField A) (hu : IsUniform A) :
    ∃ v : MulRingNorm A, IsNonarchimedean v ∧
      (inferInstance : TopologicalSpace A) = normTopology v.toRingNorm ∧
      @CompleteSpace A v.toRingNorm.toNormedRing.toUniformSpace :=
  problem1 A hA (exists_powMul_of_huber_uniform hA hu)

end LocalPerfectoid.ScottishBook
