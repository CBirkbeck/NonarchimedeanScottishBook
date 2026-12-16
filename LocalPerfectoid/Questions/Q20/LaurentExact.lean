module
public import LocalPerfectoid.Questions.Q20.LaurentUniversal
public import LocalPerfectoid.Questions.Q20.LaurentTransfer

/-! # Laurent exactness for arbitrary models of the three completed localizations -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell
open TauCeti TauCeti.Huber TauCeti.Huber.PairOfDefinition TauCeti.Localization UniformSpace
open TauCeti.ValuationSpectrum ScottishThirty.Patching ScottishNine.Laurent
attribute [local instance] Classical.decEq

variable {D : Type} [CommRing D] [UniformSpace D] [IsUniformAddGroup D]
    [IsTopologicalRing D] [IsTateRing D] [CompleteSpace D] [T2Space D]

set_option maxHeartbeats 2400000 in
/-- The universal properties of the three algebras determine their Laurent
square. Exactness is taken from the standard Tau Ceti cover. -/
theorem universal_cut [IsUniform D]
    {B C E : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B]
    [CommRing C] [UniformSpace C] [IsUniformAddGroup C]
    [IsTopologicalRing C] [IsTateRing C] [CompleteSpace C] [T2Space C]
    [CommRing E] [UniformSpace E] [IsUniformAddGroup E]
    [IsTopologicalRing E] [IsTateRing E] [CompleteSpace E] [T2Space E]
    {l' : D →+* B} {r' : D →+* C} {s' : B →+* E} {t' : C →+* E}
    (f : D) (hl : Inside f l') (hr : Exterior f r') (ho : Overlap f (s'.comp l'))
    (hs : Continuous s') (ht : Continuous t') (hc : ∀ x, s' (l' x) = t' (r' x)) :
    StrictCut l' r' s' t' := by
  obtain ⟨P⟩ := IsHuberRing.nonempty_pairOfDefinition (A := D)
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
  let _ := P.locUniformSpace T₂ f S₂ h₂
  have _ := P.isUniformAddGroup_locUniformSpace T₂ f S₂ h₂
  have _ := P.isTopologicalRing_locUniformSpace T₂ f S₂ h₂
  have _ := P.isTateRing_completion_locTopology_of_isTateRing T₂ f S₂ h₂
  let _ := P.locUniformSpace T₁₂ (1 * f) S₁₂ h₁₂
  have _ := P.isUniformAddGroup_locUniformSpace T₁₂ (1 * f) S₁₂ h₁₂
  have _ := P.isTopologicalRing_locUniformSpace T₁₂ (1 * f) S₁₂ h₁₂
  have _ := P.isTateRing_completion_locTopology_of_isTateRing T₁₂ (1 * f) S₁₂ h₁₂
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
  have hO : Overlap f (p.comp l) := by
    have he : p.comp l = P.toCompletionLoc T₁₂ (1*f) S₁₂ h₁₂ := by
      ext x
      simp [l,p]
    rw [he]
    exact canonical_overlap f P S₁₂ h₁₂
  refine strict_of_complete (cut_transfer f cut (canonical_inside f P S₁ h₁)
    (canonical_exterior f P S₂ h₂) hO ?_ ?_ hl hr ho hs ht hc) hl.1 hr.1 hs ht
  · exact P.continuous_restrictionRingHom T₁ 1 S₁ h₁ T₁₂ (1*f) S₁₂ h₁₂ f rfl
      (by simp [T₁, T₁₂])
  · exact P.continuous_restrictionRingHom T₂ f S₂ h₂ T₁₂ (1*f) S₁₂ h₁₂ 1 (mul_comm 1 f)
      (by simp [T₂,T₁₂])

end ScottishTwenty.Shell
end
