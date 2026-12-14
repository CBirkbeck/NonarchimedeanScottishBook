module

public import LocalPerfectoid.Questions.Q01.UniformMain
public import LocalPerfectoid.Shared.FieldQuestions

public section

namespace LocalPerfectoid.ScottishBook

open ScottishBookUniform

/-- The nondiscrete formulation yields an explicitly nontrivial absolute value. -/
theorem problem1_nondiscrete (A : Type*) [NormedCommRing A] [CompleteSpace A]
    [IsUltrametricDist A] (hA : IsField A)
    (hu : ∃ M : RingNorm A, IsPowMul M ∧
      (inferInstance : TopologicalSpace A) = normTopology M)
    (hd : ¬ DiscreteTopology A) :
    ∃ v : MulRingNorm A, IsNonarchimedean v ∧
      (inferInstance : TopologicalSpace A) = normTopology v.toRingNorm ∧
      @CompleteSpace A v.toRingNorm.toNormedRing.toUniformSpace ∧
      ∃ x : A, 0 < v x ∧ v x < 1 := by
  obtain ⟨v, hv, ht, hc⟩ := problem1 A hA hu
  refine ⟨v, hv, ht, hc, ?_⟩
  by_contra! h
  apply hd
  apply discreteTopology_iff_isOpen_singleton_zero.mpr
  change @IsOpen A (inferInstance : TopologicalSpace A) ({0} : Set A)
  rw [ht]
  refine (@Metric.isOpen_singleton_iff A v.toRingNorm.toNormedRing.toPseudoMetricSpace 0).mpr
    ⟨1, zero_lt_one, ?_⟩
  intro x hx
  have he : @dist A v.toRingNorm.toNormedRing.toDist x 0 = v x := by
    change v.toRingNorm (-x + 0) = v x
    rw [add_zero, map_neg_eq_map]
    rfl
  rw [he] at hx
  by_contra hne
  exact hx.not_ge (h x (lt_of_le_of_ne (apply_nonneg _ _)
    (fun hzero => hne (eq_zero_of_map_eq_zero v hzero.symm))))

/-- Check the pointwise norm identities in the separate question file. -/
theorem answer1 : ScottishBookQuestions.Question1 := by
  intro A _ _ _ hA hu
  obtain ⟨M, hpow, ht⟩ := hu
  obtain ⟨v, hv, he, hc⟩ := problem1 A hA ⟨M, fun x {n} hn => hpow x n hn, ht⟩
  exact ⟨v.toRingNorm, map_one v, map_mul v, hv, he, hc⟩

end LocalPerfectoid.ScottishBook
