module

public import LocalPerfectoid.Questions.Q05.FiveIntegral
public import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

namespace ScottishFive.TateModel
open scoped nonZeroDivisors
open TauCeti.Huber UniformSpace Topology Filter
noncomputable section

variable (p : ℕ) [Fact p.Prime] (H : Type*) [CommRing H]

theorem padic_localization : IsLocalization.Away (p : ℤ_[p]) ℚ_[p] := by
  apply IsLocalization.Away.mk
  · rw [map_natCast]
    exact isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  · intro x
    have h : Tendsto (fun n : ℕ ↦ x * (p : ℚ_[p]) ^ n) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
        (Padic.norm_p_lt_one (p := p))).const_mul x
    obtain ⟨n, hn⟩ := (h.eventually (Metric.ball_mem_nhds _ zero_lt_one)).exists
    simp only [dist_zero_right] at hn
    exact ⟨n, ⟨_, hn.le⟩, by rw [map_natCast]; rfl⟩
  · intro a b h
    exact ⟨0, by rw [PadicInt.coe_inj.mp h]⟩

theorem exists_integer_map :
    ∃ f : ℤ_[p] →+* Completion (TateModel p H), Continuous f := by
  let i := Int.castRingHom ℤ_[p]
  let : UniformSpace ℤ := UniformSpace.comap i inferInstance
  let : TopologicalSpace ℤ := (inferInstance : UniformSpace ℤ).toTopologicalSpace
  have : IsUniformAddGroup ℤ := IsUniformAddGroup.comap i
  have hi : IsUniformInducing i := ⟨rfl⟩
  have hd : DenseRange i := PadicInt.denseRange_intCast
  let f := Int.castRingHom (TateModel p H)
  have hf : UniformContinuous f := by
    apply uniformContinuous_of_continuousAt_zero
    rw [ContinuousAt, map_zero, hi.isInducing.nhds_eq_comap, map_zero]
    refine (basis p H).tendsto_right_iff.mpr fun n _ ↦ ?_
    have hpos : 0 < (p : ℝ)^(-(n:ℤ)) :=
      zpow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _
    refine Filter.mem_of_superset
      (Filter.preimage_mem_comap (Metric.ball_mem_nhds _ hpos)) fun a ha ↦ ?_
    change i a ∈ Metric.ball _ _ at ha
    rw [Metric.mem_ball, dist_zero_right, PadicInt.norm_def] at ha
    obtain ⟨b,hb⟩ := (Padic.norm_int_le_pow_iff_dvd a n (p := p)).mp ha.le
    refine mem_awayNhd.mpr ⟨(b : H), ?_⟩
    change _ = (a : TateModel p H)
    rw [hb, map_mul, map_pow, map_natCast, map_intCast, Int.cast_mul, Int.cast_pow,
      Int.cast_natCast]
  let g : ℤ →+* Completion (TateModel p H) := Completion.coeRingHom.comp f
  have hg : UniformContinuous g := (Completion.isUniformInducing_coe _).uniformContinuous.comp hf
  exact ⟨IsDenseInducing.extendRingHom hi hd hg,
    IsDenseInducing.continuous_extendRingHom hi hd hg⟩

theorem exists_padic_map :
    ∃ f : ℚ_[p] →+* Completion (TateModel p H), Continuous f := by
  obtain ⟨g, hg⟩ := exists_integer_map p H
  have : IsLocalization.Away (p : ℤ_[p]) ℚ_[p] := padic_localization p
  have hu : IsUnit (g (p : ℤ_[p])) := by
    have h := (IsLocalization.Away.algebraMap_isUnit (p : H) (S := TateModel p H)).map
      (Completion.coeRingHom : TateModel p H →+* Completion (TateModel p H))
    rw [map_natCast]
    rwa [map_natCast, map_natCast] at h
  let f : ℚ_[p] →+* Completion (TateModel p H) := IsLocalization.Away.lift (p : ℤ_[p]) hu
  refine ⟨f, continuous_of_continuousAt_zero f ?_⟩
  have ho : IsOpenEmbedding (algebraMap ℤ_[p] ℚ_[p]) := by
    have hopen : IsOpen {x : ℚ_[p] | ‖x‖ ≤ 1} := by
      simpa only [Metric.closedBall, dist_zero_right] using
        IsUltrametricDist.isOpen_closedBall (0 : ℚ_[p]) one_ne_zero
    exact hopen.isOpenEmbedding_subtypeVal
  have he : f ∘ (algebraMap ℤ_[p] ℚ_[p]) = g :=
    funext fun a ↦ IsLocalization.Away.lift_eq (S := ℚ_[p]) (p : ℤ_[p]) hu a
  simpa only [map_zero] using ho.continuousAt_iff.mp
    (show ContinuousAt (f ∘ (algebraMap ℤ_[p] ℚ_[p])) 0 from he.symm ▸ hg.continuousAt)

@[instance_reducible] def padicAlgebra : Algebra ℚ_[p] (Completion (TateModel p H)) :=
  (exists_padic_map p H).choose.toAlgebra

theorem continuous_padicAlgebra :
    letI := padicAlgebra p H
    Continuous (algebraMap ℚ_[p] (Completion (TateModel p H))) :=
  (exists_padic_map p H).choose_spec

theorem continuousSMul_padicAlgebra :
    letI := padicAlgebra p H
    ContinuousSMul ℚ_[p] (Completion (TateModel p H)) :=
  letI := padicAlgebra p H
  continuousSMul_of_algebraMap _ _ (continuous_padicAlgebra p H)

end
end ScottishFive.TateModel
