module

public import LocalPerfectoid.Questions.Q09.LaurentCover
public import LocalPerfectoid.Questions.Q09.AnalyticBound
public import LocalPerfectoid.Questions.Q09.AnalyticCharts
public import LocalPerfectoid.Questions.Q09.AnalyticStrict
import TauCeti.Topology.Algebra.Nonarchimedean.GeometricSeries

@[expose] public section
noncomputable section
namespace ScottishNine.Analytic
open TauCeti.Huber TauCeti.Huber.PairOfDefinition Topology Filter UniformSpace
open TauCeti.ValuationSpectrum ScottishBookQuestions LocalPerfectoid.IntegralChoice
open scoped Pointwise
attribute [local instance] Classical.decEq

/-! # Binary Laurent cuts over complete analytic Huber rings -/

open ScottishThirty.Patching ScottishNine.Laurent TauCeti.Localization

variable {D : Type} [CommRing D] [UniformSpace D] [IsUniformAddGroup D]
    [IsTopologicalRing D] [IsHuberRing D] [CompleteSpace D] [T0Space D]

set_option maxHeartbeats 2500000 in
/-- Strict Laurent gluing, including stability on all three completed rings. -/
theorem laurent (hD : Ideal.span {s : D | IsTopologicallyNilpotent s} = ⊤)
    {P : PairOfDefinition D} (hP : UniformCharts P) (f : D) :
    ∃ (B C E : Type) (_ : CommRing B) (_ : CommRing C) (_ : CommRing E)
      (_ : UniformSpace B) (_ : UniformSpace C) (_ : UniformSpace E)
      (_ : IsUniformAddGroup B) (_ : IsUniformAddGroup C) (_ : IsUniformAddGroup E)
      (_ : IsTopologicalRing B) (_ : IsTopologicalRing C) (_ : IsTopologicalRing E)
      (_ : IsHuberRing B) (_ : IsHuberRing C) (_ : IsHuberRing E)
      (_ : CompleteSpace B) (_ : CompleteSpace C) (_ : CompleteSpace E)
      (_ : T2Space B) (_ : T2Space C) (_ : T2Space E)
      (PB : PairOfDefinition B) (PC : PairOfDefinition C) (PE : PairOfDefinition E)
      (l : D →+* B) (r : D →+* C) (p : B →+* E) (q : C →+* E),
      UniformCharts PB ∧ UniformCharts PC ∧ UniformCharts PE ∧
      StrictCut l r p q ∧ IsPowerBounded (l f) ∧
      (∃ y : C, r f * y = 1 ∧ IsPowerBounded y) := by
  have : IsUniform D := uniform hP
  let S₁ := Localization.Away (1 : D)
  let S₂ := Localization.Away f
  let S₁₂ := Localization.Away (1 * f)
  let T₁ : Finset D := {f, 1}
  let T₂ : Finset D := {1}
  let T₁₂ : Finset D := {f * f, f, 1}
  have hT (T : Finset D) (h : 1 ∈ T) : IsOpen (Ideal.span (T : Set D) : Set D) := by
    rw [Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (show 1 ∈ (T : Set D) from h)) isUnit_one]
    simp
  have h₁ := P.hasDenominatorPower_denom_one T₁ S₁
  have h₂ := P.hasDenominatorPower_of_isOpen_span T₂ f S₂ (hT T₂ (by simp [T₂]))
  have h₁₂ := P.hasDenominatorPower_mul T₁ T₂ T₁₂ 1 f S₁ S₂ S₁₂
    (by simp [T₁, T₁₂]) (by simp [T₂, T₁₂]) h₁ h₂
  let _ := P.locUniformSpace T₁ 1 S₁ h₁
  have _ := P.isUniformAddGroup_locUniformSpace T₁ 1 S₁ h₁
  have _ := P.isTopologicalRing_locUniformSpace T₁ 1 S₁ h₁
  have _ := P.isHuberRing_completion_locTopology T₁ 1 S₁ h₁
  have hB := charts P hP T₁ 1 S₁ h₁
    (hT T₁ (by simp [T₁]))
  let _ := P.locUniformSpace T₂ f S₂ h₂
  have _ := P.isUniformAddGroup_locUniformSpace T₂ f S₂ h₂
  have _ := P.isTopologicalRing_locUniformSpace T₂ f S₂ h₂
  have _ := P.isHuberRing_completion_locTopology T₂ f S₂ h₂
  have hC := charts P hP T₂ f S₂ h₂
    (hT T₂ (by simp [T₂]))
  let _ := P.locUniformSpace T₁₂ (1 * f) S₁₂ h₁₂
  have _ := P.isUniformAddGroup_locUniformSpace T₁₂ (1 * f) S₁₂ h₁₂
  have _ := P.isTopologicalRing_locUniformSpace T₁₂ (1 * f) S₁₂ h₁₂
  have _ := P.isHuberRing_completion_locTopology T₁₂ (1 * f) S₁₂ h₁₂
  have hE := charts P hP T₁₂ (1 * f) S₁₂ h₁₂
    (hT T₁₂ (by simp [T₁₂]))
  let l := P.toCompletionLoc T₁ 1 S₁ h₁
  let r := P.toCompletionLoc T₂ f S₂ h₂
  let p := P.restrictionRingHom T₁ 1 S₁ h₁ T₁₂ (1 * f) S₁₂ h₁₂ f rfl (by simp [T₁, T₁₂])
  let q := P.restrictionRingHom T₂ f S₂ h₂ T₁₂ (1 * f) S₁₂ h₁₂ 1 (mul_comm 1 f) (by simp [T₂, T₁₂])
  have hρ : Continuous (l.prod r) := (P.continuous_toCompletionLoc T₁ 1 S₁ h₁).prodMk
    (P.continuous_toCompletionLoc T₂ f S₂ h₂)
  have hcl : IsClosedEmbedding (l.prod r) := by
    suffices hi : IsInducing (l.prod r) from
      (AddMonoidHom.isUniformEmbedding_of_isEmbedding hi.isEmbedding).isClosedEmbedding
    apply inducing hD _ hρ
    refine Filter.mem_comap.mpr ⟨_, prod_mem_nhds
      ((localizationUniform P T₁ 1 S₁ h₁).hasBasis_nhds_zero_completion.mem_of_mem (i := 0) trivial)
      ((localizationUniform P T₂ f S₂ h₂).hasBasis_nhds_zero_completion.mem_of_mem (i := 0) trivial),
      fun a ha => ?_⟩
    simp only [Set.mem_preimage, Set.mem_prod, l, r, RingHom.prod_apply, toCompletionLoc_apply,
      SetLike.mem_coe, coe_mem_completionIdealImage_iff, localizationUniform_idealImage,
      locIdealImage_zero, Subring.mem_toAddSubgroup] at ha
    exact isPowerBounded_of_algebraMap_mem_locSubring_laurentCover P f ha.1 ha.2
  obtain ⟨hd,hk⟩ := laurent_approximation P f S₁ S₂ S₁₂ h₁ h₂ h₁₂
  have cut : Cut l r p q := by
    constructor
    · intro x
      simp only [l,r,p,q, ← RingHom.comp_apply, restrictionRingHom_comp_toCompletionLoc]
    · intro x y hx hy
      exact hcl.injective (Prod.ext hx hy)
    · intro x y h
      obtain ⟨a, ha⟩ := hcl.isClosed_range.closure_subset (hk x y h)
      exact ⟨a, congrArg Prod.fst ha, congrArg Prod.snd ha⟩
    · exact hd
  have H : StrictCut l r p q := ScottishNine.Analytic.strict_of_complete hD cut
    (P.continuous_toCompletionLoc T₁ 1 S₁ h₁) (P.continuous_toCompletionLoc T₂ f S₂ h₂)
    (P.continuous_restrictionRingHom T₁ 1 S₁ h₁ T₁₂ (1 * f) S₁₂ h₁₂ f rfl (by simp [T₁, T₁₂]))
    (P.continuous_restrictionRingHom T₂ f S₂ h₂ T₁₂ (1 * f) S₁₂ h₁₂ 1 (mul_comm 1 f)
      (by simp [T₂, T₁₂]))
  have hl : IsPowerBounded (l f) := by
    have h := isPowerBounded_completion_coe_of_isPowerBounded
      (P.isPowerBounded_divBy_locUniformSpace T₁ 1 S₁ h₁ (t := f) (by simp [T₁]))
    rw [show (divBy f 1 : S₁) = algebraMap D S₁ f by
      simpa using divBy_mul_cancel_right (S := S₁) f 1] at h
    simpa only [l, toCompletionLoc_apply] using h
  let y : Completion S₂ := ((divBy 1 f : S₂) : Completion S₂)
  have hy : IsPowerBounded y := isPowerBounded_completion_coe_of_isPowerBounded
    (P.isPowerBounded_divBy_locUniformSpace T₂ f S₂ h₂ (t := 1) (by simp [T₂]))
  have he : r f * y = 1 := by
    simp [r, y, ← Completion.coe_mul, Completion.coe_one]
  exact ⟨Completion S₁, Completion S₂, Completion S₁₂,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, P.completionLocalization T₁ 1 S₁ h₁,
    P.completionLocalization T₂ f S₂ h₂, P.completionLocalization T₁₂ (1 * f) S₁₂ h₁₂,
    l, r, p, q, hB, hC, hE, H, hl, y, he, hy⟩

end ScottishNine.Analytic
end
