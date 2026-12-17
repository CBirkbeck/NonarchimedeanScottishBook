module

public import LocalPerfectoid.Questions.Q18.CoverGlue

/-! # Laurent cuts of Huber pairs give descent squares -/

@[expose] public section
noncomputable section

namespace ScottishEighteen.Patch

open TauCeti.Huber TauCeti.Huber.PairOfDefinition TauCeti.ValuationSpectrum
open UniformSpace
open scoped Pointwise
attribute [local instance] Classical.decEq

section Restriction

variable {A Z : Type}
  [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
  [CommRing Z] [UniformSpace Z] [IsUniformAddGroup Z] [IsTopologicalRing Z]
  [IsHuberRing Z] [T2Space Z] [CompleteSpace Z]

/-- Identify the ring map on a geometric restriction by its composite. -/
theorem restriction_pair (P : PairOfDefinition A) (S : Pair A)
    (hP : P.ringOfDefinition ≤ S.plus) (T : Finset A) (s : A) (B : Type)
    [CommRing B] [Algebra A B] [IsLocalization.Away s B] (h : HasDenominatorPower P T s B)
    {W : Pair Z} (w : S.Hom W)
    (hw : ∀ y, w.spaComap y ∈ Subtype.val ⁻¹' rationalSubset S.plus T s) :
    letI := P.locUniformSpace T s B h
    letI := P.isUniformAddGroup_locUniformSpace T s B h
    letI := P.isTopologicalRing_locUniformSpace T s B h
    letI := P.isHuberRing_completion_locTopology T s B h
    ∀ φ : Completion B →+* Z, Continuous φ → φ.comp (P.toCompletionLoc T s B h) = w.toRingHom →
      ∃ i : (P.rationalLocalizationPair S hP T s B h).Hom W,
        i.comp (P.toCompletionLocHom S hP T s B h) = w ∧ i.toRingHom = φ := by
  let _ := P.locUniformSpace T s B h
  have _ := P.isUniformAddGroup_locUniformSpace T s B h
  have _ := P.isTopologicalRing_locUniformSpace T s B h
  have _ := P.isHuberRing_completion_locTopology T s B h
  intro φ hφ hc
  obtain ⟨i, hi, -⟩ := (rational_represents P S hP T s B h).lift Z W w hw
  refine ⟨i, hi, P.completion_locTopology_ringHom_ext_of_continuous T s B h _ _
    i.continuous_toRingHom hφ ?_⟩
  rw [hc]
  simpa only [Pair.Hom.toRingHom_comp, toRingHom_toCompletionLocHom] using
    congrArg Pair.Hom.toRingHom hi

end Restriction

variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
  [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A] [IsStablyUniform A]

def HasSquare (S : Pair A) (V V' : Set (spa S.plus)) : Prop :=
  ∃ (B C D : Type) (_ : CommRing B) (_ : CommRing C) (_ : CommRing D)
    (_ : UniformSpace B) (_ : UniformSpace C) (_ : UniformSpace D)
    (_ : IsUniformAddGroup B) (_ : IsUniformAddGroup C) (_ : IsUniformAddGroup D)
    (_ : IsTopologicalRing B) (_ : IsTopologicalRing C) (_ : IsTopologicalRing D)
    (_ : IsTateRing B) (_ : IsTateRing C) (_ : IsTateRing D)
    (_ : CompleteSpace B) (_ : CompleteSpace C) (_ : CompleteSpace D)
    (_ : T2Space B) (_ : T2Space C) (_ : T2Space D)
    (_ : IsStablyUniform B) (_ : IsStablyUniform C) (_ : IsStablyUniform D)
    (T : Pair B) (U : Pair C) (W : Pair D)
    (l : S.Hom T) (r : S.Hom U) (p : T.Hom W) (q : U.Hom W),
    Square l r p q V V'

/-- Every Laurent cut on a complete Hausdorff stably uniform Tate pair gives
a square for effective finite étale descent. -/
theorem laurent_square (S : Pair A) (P : PairOfDefinition A) (hP : P.ringOfDefinition ≤ S.plus)
    (f : A) :
    HasSquare S (Subtype.val ⁻¹' rationalSubset S.plus {f, 1} 1)
      (Subtype.val ⁻¹' rationalSubset S.plus {1} f) := by
  let S₁ := Localization.Away (1 : A)
  let S₂ := Localization.Away f
  let S₁₂ := Localization.Away (1 * f)
  let T₁ : Finset A := {f, 1}
  let T₂ : Finset A := {1}
  let T₁₂ : Finset A := {f * f, f, 1}
  let h₁ := P.hasDenominatorPower_denom_one T₁ S₁
  let h₂ := P.hasDenominatorPower_of_isOpen_span T₂ f S₂ (by
    rw [Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (show 1 ∈ (T₂ : Set A) by simp [T₂]))
      isUnit_one]
    simp)
  let h₁₂ := P.hasDenominatorPower_mul T₁ T₂ T₁₂ 1 f S₁ S₂ S₁₂
    (by simp [T₁, T₁₂]) (by simp [T₂, T₁₂]) h₁ h₂
  let _ := P.locUniformSpace T₁ 1 S₁ h₁
  let _ := P.isUniformAddGroup_locUniformSpace T₁ 1 S₁ h₁
  let _ := P.isTopologicalRing_locUniformSpace T₁ 1 S₁ h₁
  let _ := P.locUniformSpace T₂ f S₂ h₂
  let _ := P.isUniformAddGroup_locUniformSpace T₂ f S₂ h₂
  let _ := P.isTopologicalRing_locUniformSpace T₂ f S₂ h₂
  let _ := P.locUniformSpace T₁₂ (1 * f) S₁₂ h₁₂
  let _ := P.isUniformAddGroup_locUniformSpace T₁₂ (1 * f) S₁₂ h₁₂
  let _ := P.isTopologicalRing_locUniformSpace T₁₂ (1 * f) S₁₂ h₁₂
  let l := P.toCompletionLoc T₁ 1 S₁ h₁
  let r := P.toCompletionLoc T₂ f S₂ h₂
  let p := P.restrictionRingHom T₁ 1 S₁ h₁ T₁₂ (1 * f) S₁₂ h₁₂ f rfl (by simp [T₁, T₁₂])
  let q := P.restrictionRingHom T₂ f S₂ h₂ T₁₂ (1 * f) S₁₂ h₁₂ 1 (mul_comm 1 f) (by simp [T₂, T₁₂])
  have hT (T : Finset A) (h : 1 ∈ T) : IsOpen (Ideal.span (T : Set A) : Set A) := by
    rw [Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (show 1 ∈ (T : Set A) from h)) isUnit_one]
    simp
  have _ := P.isTateRing_completion_locTopology_of_isTateRing T₁ 1 S₁ h₁
  have _ := P.isStablyUniform_completion_locTopology T₁ 1 S₁ h₁ (hT T₁ (by simp [T₁]))
  have _ := P.isTateRing_completion_locTopology_of_isTateRing T₂ f S₂ h₂
  have _ := P.isStablyUniform_completion_locTopology T₂ f S₂ h₂ (hT T₂ (by simp [T₂]))
  have _ := P.isTateRing_completion_locTopology_of_isTateRing T₁₂ (1 * f) S₁₂ h₁₂
  have _ := P.isStablyUniform_completion_locTopology T₁₂ (1 * f) S₁₂ h₁₂ (hT T₁₂ (by simp [T₁₂]))

  let T := P.rationalLocalizationPair S hP T₁ 1 S₁ h₁
  let U := P.rationalLocalizationPair S hP T₂ f S₂ h₂
  let W := P.rationalLocalizationPair S hP T₁₂ (1 * f) S₁₂ h₁₂
  let l' : S.Hom T := P.toCompletionLocHom S hP T₁ 1 S₁ h₁
  let r' : S.Hom U := P.toCompletionLocHom S hP T₂ f S₂ h₂
  let w : S.Hom W := P.toCompletionLocHom S hP T₁₂ (1 * f) S₁₂ h₁₂
  have hl : l'.toRingHom = l := P.toRingHom_toCompletionLocHom S hP T₁ 1 S₁ h₁
  have hr : r'.toRingHom = r := P.toRingHom_toCompletionLocHom S hP T₂ f S₂ h₂
  have hw : w.toRingHom = P.toCompletionLoc T₁₂ (1 * f) S₁₂ h₁₂ :=
    P.toRingHom_toCompletionLocHom S hP T₁₂ (1 * f) S₁₂ h₁₂
  have ho : Represents w ((Subtype.val ⁻¹' rationalSubset S.plus T₁ 1) ∩
      (Subtype.val ⁻¹' rationalSubset S.plus T₂ f)) := by
    have hnum : insert (1 : A) T₁ * insert f T₂ = T₁₂ := by
      ext
      simp [T₁, T₂, T₁₂, Finset.mem_mul, eq_comm]
      tauto
    rw [← Set.preimage_inter, rationalSubset_inter, hnum]
    exact rational_represents P S hP T₁₂ (1 * f) S₁₂ h₁₂
  obtain ⟨p', hp, hp'⟩ := restriction_pair P S hP T₁ 1 S₁ h₁ w (fun y ↦ (ho.image y).1) p
    (P.continuous_restrictionRingHom T₁ 1 S₁ h₁ T₁₂ (1 * f) S₁₂ h₁₂ f rfl (by simp [T₁, T₁₂]))
    ((P.restrictionRingHom_comp_toCompletionLoc T₁ 1 S₁ h₁ T₁₂ (1 * f) S₁₂ h₁₂ f rfl
      (by simp [T₁, T₁₂])).trans hw.symm)
  obtain ⟨q', hq, hq'⟩ := restriction_pair P S hP T₂ f S₂ h₂ w (fun y ↦ (ho.image y).2) q
    (P.continuous_restrictionRingHom T₂ f S₂ h₂ T₁₂ (1 * f) S₁₂ h₁₂ 1 (mul_comm 1 f)
      (by simp [T₂, T₁₂]))
    ((P.restrictionRingHom_comp_toCompletionLoc T₂ f S₂ h₂ T₁₂ (1 * f) S₁₂ h₁₂ 1 (mul_comm 1 f)
      (by simp [T₂, T₁₂])).trans hw.symm)
  refine ⟨Completion S₁, Completion S₂, Completion S₁₂,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    T, U, W, l', r', p', q', rational_represents P S hP T₁ 1 S₁ h₁,
    rational_represents P S hP T₂ f S₂ h₂, ?_, hp.trans hq.symm, ?_⟩
  · rw [hp]; exact ho
  · rw [hl, hr, hp', hq']
    exact laurent P f

end ScottishEighteen.Patch
end
