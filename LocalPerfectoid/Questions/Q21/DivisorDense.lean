module

public import LocalPerfectoid.Questions.Q21.RootStrict

/-! # Density on the branch divisor after adjoining a bounded inverse

Modulo the branch parameter the inverse already comes from the source:
the idempotent of the open unit ball dies since it becomes topologically
nilpotent. Use this only after the quotient has been proved separated.
-/

@[expose] public section
noncomputable section

namespace ScottishTwentyOne.TameRoot

open TauCeti TauCeti.Huber Topology Filter ScottishNine.Laurent
open TauCeti.Huber.PairOfDefinition TauCeti.Localization UniformSpace

variable {A D E : Type} [CommRing A] [CommRing D] [CommRing E]
    [TopologicalSpace D] [IsTopologicalRing D] [IsTateRing D]

omit [IsTateRing D] [IsTopologicalRing D] in
theorem inverse_image [TopologicalSpace E] [IsTopologicalRing E] [T2Space E]
    [NonarchimedeanAddGroup E] (ρ : D →+* E) (hρ : Continuous ρ)
    (x : D) (hx : Clopen.Dual x)
    (y : E) (hy : IsPowerBounded y) (he : ρ x * y = 1) :
    ∃ a : D, ρ a * ρ x = 1 := by
  obtain ⟨e,a,hi,_,hn,ha,_,_⟩ := hx
  have hn' : IsTopologicallyNilpotent (ρ e) := by
    have h := hy.isTopologicallyNilpotent_mul (hn.map hρ)
    rwa [map_mul,mul_comm y, mul_assoc, he, mul_one] at h
  have hz : ρ e = 0 := by
    apply tendsto_nhds_unique tendsto_const_nhds (hn'.congr' _)
    exact (eventually_gt_atTop 0).mono fun n hn ↦ (hi.map ρ).pow_eq hn.ne'
  exact ⟨a, by rw [← map_mul,ha,map_sub,map_one,hz,sub_zero]⟩

theorem dense_divisor (z : A) (σ : A →+* D) (hd : Strict z σ)
    (P : PairOfDefinition D) (T : Finset D) (s : D)
    (h : P.HasDenominatorPower T s (Localization.Away s)) (hT : 1 ∈ T)
    (hs : Clopen.Dual (π (σ z) s)) :
    letI := P.locUniformSpace T s (Localization.Away s) h
    haveI := P.isUniformAddGroup_locUniformSpace T s (Localization.Away s) h
    haveI := P.isTopologicalRing_locUniformSpace T s (Localization.Away s) h
    let l := P.toCompletionLoc T s (Localization.Away s) h
    IsInducing (fun t ↦ l (σ z) * t) →
      DenseRange ((π (l (σ z))).comp (l.comp σ)) := by
  let S := Localization.Away s
  let := P.locUniformSpace T s S h
  have := P.isUniformAddGroup_locUniformSpace T s S h
  have := P.isTopologicalRing_locUniformSpace T s S h
  have := P.isTateRing_completion_locTopology_of_isTateRing T s S h
  let l := P.toCompletionLoc T s S h
  have hl : Continuous l := P.continuous_toCompletionLoc T s S h
  let u := l (σ z)
  intro _ hi
  let φ := AddMonoidHom.mulLeft u
  have hφ : IsEmbedding φ := (show IsInducing φ from hi).isEmbedding
  have hcl : IsClosedEmbedding (fun a : Completion S ↦ u * a) :=
    (AddMonoidHom.isUniformEmbedding_of_isEmbedding hφ).isClosedEmbedding
  have := closed_span hcl
  have : T2Space (Mod u) := by infer_instance
  let ρ := descend l (show l (σ z) = u from rfl)
  have hρ : Continuous ρ := continuous_descend hl rfl
  let y : Completion S := ((divBy 1 s : S) : Completion S)
  have hy : IsPowerBounded y := isPowerBounded_completion_coe_of_isPowerBounded
    (P.isPowerBounded_divBy_locUniformSpace T s S h hT)
  have he : l s * y = 1 := by
    simp [l,y,← Completion.coe_mul,Completion.coe_one]
  obtain ⟨ϖ,hϖ⟩ := IsTateRing.exists_isPseudoUniformizer (A := Completion S)
  have hc : Continuous (π u) := (QuotientRing.isOpenQuotientMap_mk _).continuous
  obtain ⟨a,ha⟩ := inverse_image ρ hρ _ hs (π u y)
    (hy.map_of_isPseudoUniformizer hϖ hc.continuousAt)
    (by change π u (l s) * π u y = 1; rw [← map_mul,he,map_one])
  have hr : DenseRange ρ := by
    have hq : Function.Surjective (π u) := Ideal.Quotient.mk_surjective
    refine (hq.denseRange.comp Completion.denseRange_coe hc).mono ?_
    rintro _ ⟨w,rfl⟩
    obtain ⟨n,b,hb⟩ := IsLocalization.Away.surj s w
    have hmul : (w : Completion S) * l s ^ n = l b := by
      have eq := congrArg (Completion.coeRingHom : S →+* Completion S) hb
      rw [map_mul,map_pow] at eq
      simp only [l,toCompletionLoc_apply]
      exact eq
    refine ⟨π (σ z) b * a ^ n,?_⟩
    change ρ _ = π u (w : Completion S)
    rw [map_mul, map_pow]
    change π u (l b) * ρ a ^ n = _
    rw [← hmul,map_mul,map_pow,mul_assoc,← mul_pow,mul_comm (π u (l s))]
    change π u _ * (ρ a * ρ (π (σ z) s)) ^ n = _
    rw [ha,one_pow,mul_one]
  exact hr.comp hd.2 hρ

attribute [local instance] Classical.decEq

theorem strict_of_inducing (z : A) (σ : A →+* D) (hd : Strict z σ)
    (hs : ∀ x : Mod (σ z), Clopen.Split x ∧ Clopen.Dual x)
    (P : PairOfDefinition D) (T : Finset D) (s : D)
    (h : P.HasDenominatorPower T s (Localization.Away s))
    (hT : (s = 1 ∧ ∃ f, T = {f, 1}) ∨ ∃ f, s = f ∧ T = {1}) :
    letI := P.locUniformSpace T s (Localization.Away s) h
    haveI := P.isUniformAddGroup_locUniformSpace T s (Localization.Away s) h
    haveI := P.isTopologicalRing_locUniformSpace T s (Localization.Away s) h
    let l := P.toCompletionLoc T s (Localization.Away s) h
    IsInducing (fun t ↦ l (σ z) * t) → Strict z (l.comp σ) := by
  have ht : 1 ∈ T := by
    rcases hT with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ <;> simp
  intro l hi
  exact ⟨hi,dense_divisor z σ hd P T s h ht (hs _).2 hi⟩

end ScottishTwentyOne.TameRoot
end
