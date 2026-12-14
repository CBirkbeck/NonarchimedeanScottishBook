module

public import LocalPerfectoid.Questions.Q01.UniformChange

@[expose] public section

/-! # Problem 1 of the Nonarchimedean Scottish Book -/

namespace ScottishBookUniform

variable {A : Type*} [Field A]

/-- The discrete case admits the trivial absolute value. -/
private theorem discrete_norm (N : RingNorm A) (δ : ℝ) (hδ : 0 < δ)
    (h : ∀ z : A, N z < δ → z = 0) :
    ∃ v : MulRingNorm A, IsNonarchimedean v ∧ normTopology N = normTopology v.toRingNorm := by
  classical
  let v : MulRingNorm A := 1
  have hv (x : A) : v.toRingNorm x = if x = 0 then 0 else 1 := MulRingNorm.apply_one A x
  refine ⟨v, ?_, (ringNorm_topology_eq_iff _ _).mpr ⟨?_, ?_⟩⟩
  · exact AbsoluteValue.isNonarchimedean_trivial
  · intro ε hε
    exact ⟨δ, hδ, fun x hx => by rw [h x hx, map_zero]; exact hε⟩
  · intro ε hε
    refine ⟨1, zero_lt_one, fun x hx => ?_⟩
    by_cases hx' : x = 0
    · rwa [hx', map_zero]
    · simp [hv, hx'] at hx

theorem uniform_field (N : RingNorm A) (hc : @CompleteSpace A N.toNormedRing.toUniformSpace)
    (hna : IsNonarchimedean N) (M : RingNorm A) (hm : IsPowMul M)
    (ht : normTopology N = normTopology M) :
    ∃ v : MulRingNorm A, IsNonarchimedean v ∧ normTopology N = normTopology v.toRingNorm := by
  obtain ⟨δ, hδ, h⟩ := ((ringNorm_topology_eq_iff N M).mp ht).1 1 zero_lt_one
  by_cases hsmall : ∃ z : A, N z < δ ∧ z ≠ 0
  · obtain ⟨z, hz, hne⟩ := hsmall
    have hM := ultrametric_of_continuous N M hna hm
      ⟨z, hne, fun b hb => h b (hb.trans_lt hz)⟩
    obtain ⟨B, hB, hb, hmul, -⟩ :=
      norm_exists M hm hM (ringNorm_complete N M ht hc) z hne (h z hz)
    have h₁ : B 1 = 1 := by
      have hn : B 1 ≠ 0 := fun he => one_ne_zero (eq_zero_of_map_eq_zero B he)
      exact (mul_eq_left₀ hn).mp ((hmul 1 1).symm.trans (by rw [mul_one]))
    let v : MulRingNorm A :=
      { B.toAddGroupNorm with
        map_one' := h₁
        map_mul' := hmul }
    exact ⟨v, hb, ht.trans hB⟩
  · exact discrete_norm N δ hδ fun z hz => by_contra fun hne => hsmall ⟨z, hz, hne⟩

end ScottishBookUniform

namespace LocalPerfectoid.ScottishBook
open ScottishBookUniform

/-- An ultrametric Banach ring whose underlying ring is a field and whose
topology admits a power-multiplicative norm admits a multiplicative
nonarchimedean norm inducing exactly that topology. -/
theorem problem1 (A : Type*) [NormedCommRing A] [CompleteSpace A] [IsUltrametricDist A]
    (hA : IsField A)
    (hu : ∃ M : RingNorm A, IsPowMul M ∧
      (inferInstance : TopologicalSpace A) = normTopology M) :
    ∃ v : MulRingNorm A, IsNonarchimedean v ∧
      (inferInstance : TopologicalSpace A) = normTopology v.toRingNorm ∧
      @CompleteSpace A v.toRingNorm.toNormedRing.toUniformSpace := by
  let N := normRingNorm A
  have hm : (inferInstance : MetricSpace A) = N.toNormedRing.toMetricSpace := by
    apply MetricSpace.ext
    refine congrArg (@Dist.mk A) (funext fun x => funext fun y => ?_)
    change dist x y = ‖-x + y‖
    rw [dist_comm, dist_eq_norm, sub_eq_neg_add]
  have he : (inferInstance : UniformSpace A) = N.toNormedRing.toUniformSpace :=
    congrArg (fun m : MetricSpace A => m.toUniformSpace) hm
  have ht := congrArg (fun u : UniformSpace A => u.toTopologicalSpace) he
  have hc : @CompleteSpace A N.toNormedRing.toUniformSpace := he ▸ (inferInstance : CompleteSpace A)
  let _ := hA.toField
  obtain ⟨M, hp, htop⟩ := hu
  obtain ⟨v, hv, hv'⟩ := uniform_field N hc IsUltrametricDist.isNonarchimedean_norm M hp
    (ht.symm.trans htop)
  exact ⟨v, hv, ht.trans hv', ringNorm_complete N v.toRingNorm hv' hc⟩

end LocalPerfectoid.ScottishBook
