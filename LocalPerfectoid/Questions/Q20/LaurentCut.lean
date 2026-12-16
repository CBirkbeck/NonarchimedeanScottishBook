module
public import LocalPerfectoid.Questions.Q20.LaurentLift
import Mathlib.Tactic.Ring

/-! # Almost integral exactness on a cut defined by compatible roots -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Laurent
open TauCeti TauCeti.Huber TauCeti.Perfectoid LocalPerfectoid.ScottishBook.Step
open TauCeti.Huber.PairOfDefinition TauCeti.Localization UniformSpace ScottishNine.Laurent
open ScottishThirty.Patching TauCeti.ValuationSpectrum
attribute [local instance] Classical.decEq

variable {D : Type} [CommRing D] [UniformSpace D] [IsUniformAddGroup D]
    [IsTopologicalRing D] [IsTateRing D] [CompleteSpace D] [T2Space D]
    {m : ℕ} [hm : Fact m.Prime] [IsPerfectoidTateRing m D]

set_option maxHeartbeats 2000000 in
theorem exists_cut (f : D) (a b : ℕ → powerBoundedSubring D)
    (ha : IsUnit (a 0 : D)) (hfg : f * (a 0 : D) = b 0)
    (ha' : ∀ n, a (n+1)^m = a n) (hb' : ∀ n, b (n+1)^m = b n)
    (w : powerBoundedSubring D) (hw : IsPseudoUniformizer (w:D))
    (hd : (w^2)^m ∣ (m:powerBoundedSubring D)) :
    ∃ (B C E : Type) (_ : CommRing B) (_ : CommRing C) (_ : CommRing E)
      (_ : UniformSpace B) (_ : UniformSpace C) (_ : UniformSpace E)
      (_ : IsUniformAddGroup B) (_ : IsUniformAddGroup C) (_ : IsUniformAddGroup E)
      (_ : IsTopologicalRing B) (_ : IsTopologicalRing C) (_ : IsTopologicalRing E)
      (_ : IsTateRing B) (_ : IsTateRing C) (_ : IsTateRing E)
      (_ : CompleteSpace B) (_ : CompleteSpace C) (_ : CompleteSpace E)
      (_ : T2Space B) (_ : T2Space C) (_ : T2Space E)
      (_ : IsStablyUniform B) (_ : IsStablyUniform C) (_ : IsStablyUniform E)
      (l : D →+* B) (r : D →+* C) (p : B →+* E) (q : C →+* E),
      StrictCut l r p q ∧ IsPowerBounded (l f) ∧
      (∃ y : C, r f * y = 1 ∧ IsPowerBounded y) ∧
      ∀ z : E, IsPowerBounded z → p (l (w:D))^3*z ∈ image p q := by
  have : IsStablyUniform D := stable m D
  obtain ⟨P⟩ := IsHuberRing.nonempty_pairOfDefinition (A := D)
  have : IsUniform D := IsStablyUniform.isUniform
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
  have _ := P.isTateRing_completion_locTopology_of_isTateRing T₁ 1 S₁ h₁
  have _ := P.isStablyUniform_completion_locTopology T₁ 1 S₁ h₁
    (hT T₁ (by simp [T₁]))
  let _ := P.locUniformSpace T₂ f S₂ h₂
  have _ := P.isUniformAddGroup_locUniformSpace T₂ f S₂ h₂
  have _ := P.isTopologicalRing_locUniformSpace T₂ f S₂ h₂
  have _ := P.isTateRing_completion_locTopology_of_isTateRing T₂ f S₂ h₂
  have _ := P.isStablyUniform_completion_locTopology T₂ f S₂ h₂
    (hT T₂ (by simp [T₂]))
  let _ := P.locUniformSpace T₁₂ (1 * f) S₁₂ h₁₂
  have _ := P.isUniformAddGroup_locUniformSpace T₁₂ (1 * f) S₁₂ h₁₂
  have _ := P.isTopologicalRing_locUniformSpace T₁₂ (1 * f) S₁₂ h₁₂
  have _ := P.isTateRing_completion_locTopology_of_isTateRing T₁₂ (1 * f) S₁₂ h₁₂
  have _ := P.isStablyUniform_completion_locTopology T₁₂ (1 * f) S₁₂ h₁₂
    (hT T₁₂ (by simp [T₁₂]))
  let l := P.toCompletionLoc T₁ 1 S₁ h₁
  let r := P.toCompletionLoc T₂ f S₂ h₂
  let p := P.restrictionRingHom T₁ 1 S₁ h₁ T₁₂ (1 * f) S₁₂ h₁₂ f rfl (by simp [T₁, T₁₂])
  let q := P.restrictionRingHom T₂ f S₂ h₂ T₁₂ (1 * f) S₁₂ h₁₂ 1 (mul_comm 1 f) (by simp [T₂, T₁₂])
  have hex : Function.Exact (l.prod r) (delta p q) :=
    laurentCover_exact_of_isUniform P f S₁ S₂ h₂ S₁₂
  have cut : Cut l r p q := by
    constructor
    · intro x
      exact sub_eq_zero.mp ((hex (l x, r x)).mpr ⟨x, rfl⟩)
    · intro x y hx hy
      exact (isClosedEmbedding_laurentCover_of_isUniform P f S₁ S₂ h₂).injective (Prod.ext hx hy)
    · intro x y h
      obtain ⟨a, ha⟩ := (hex (x, y)).mp (sub_eq_zero.mpr h)
      exact ⟨a, congrArg Prod.fst ha, congrArg Prod.snd ha⟩
    · exact laurent_surjective P f S₁ S₂ S₁₂ h₁ h₂ h₁₂
  have H : StrictCut l r p q := strict_of_complete cut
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
  refine ⟨Completion S₁, Completion S₂, Completion S₁₂,
    inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    l, r, p, q, H, hl, ⟨y, he, hy⟩,?_⟩
  have : IsTateRing S₁₂ := by
    have _ := P.isHuberRing_locUniformSpace T₁₂ (1*f) S₁₂ h₁₂
    apply IsTateRing.of_continuous (φ := algebraMap D S₁₂)
    have hh := P.continuous_algebraMap_locTopology T₁₂ (1*f) S₁₂ h₁₂
    rwa [← P.locUniformSpace_toTopologicalSpace T₁₂ _ S₁₂ h₁₂] at hh
  exact lift H f hl y he hy P h₁₂ a b ha hfg ha' hb' w hw hd Completion.coeRingHom
    (Completion.continuous_coe _) Completion.denseRange_coe
    (fun z ↦ by simp [l,p, toCompletionLoc_apply]) (fun _ ↦ isPowerBounded_completion_coe_iff.mp)

end ScottishTwenty.Laurent
end
