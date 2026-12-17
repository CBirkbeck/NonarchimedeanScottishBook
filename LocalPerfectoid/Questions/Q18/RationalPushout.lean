module

public import TauCeti.RingTheory.Huber.TensorProduct.Pushout
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Localization.UniversalProperty.Pair
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Localization.CompletedHomeomorph

/-! # Rational restriction as a completed pushout -/

@[expose] public section
noncomputable section

namespace ScottishEighteen.Patch

open TauCeti.Huber TauCeti.Huber.PairOfDefinition TauCeti.ValuationSpectrum

variable {A B C D : Type}
  [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
  [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B]
  [CommRing C] [TopologicalSpace C] [IsTopologicalRing C] [IsHuberRing C]
  [CommRing D] [TopologicalSpace D] [IsTopologicalRing D] [IsHuberRing D]
  {S : Pair A} {T : Pair B} {U : Pair C} {W : Pair D}

/-- The geometric universal property of a restriction, expressed for complete targets. -/
structure Represents (r : S.Hom T) (V : Set (spa S.plus)) : Prop where
  image : ∀ y : spa T.plus, r.spaComap y ∈ V
  lift : ∀ (L : Type) [CommRing L] [UniformSpace L] [IsUniformAddGroup L]
      [IsTopologicalRing L] [IsHuberRing L] [CompleteSpace L] [T2Space L]
      (Z : Pair L) (a : S.Hom Z), (∀ y, a.spaComap y ∈ V) →
      ∃! b : T.Hom Z, b.comp r = a

/-- Every actual rational localization represents the corresponding open. -/
theorem rational_represents (P : PairOfDefinition A) (S : Pair A)
    (hP : P.ringOfDefinition ≤ S.plus) (T : Finset A) (s : A) (B : Type)
    [CommRing B] [Algebra A B] [IsLocalization.Away s B] (h : HasDenominatorPower P T s B) :
    letI := P.locUniformSpace T s B h
    letI := P.isUniformAddGroup_locUniformSpace T s B h
    letI := P.isTopologicalRing_locUniformSpace T s B h
    letI := P.isHuberRing_completion_locTopology T s B h
    Represents (P.toCompletionLocHom S hP T s B h)
      (Subtype.val ⁻¹' rationalSubset S.plus T s) := by
  let _ := P.locUniformSpace T s B h
  let _ := P.isUniformAddGroup_locUniformSpace T s B h
  let _ := P.isTopologicalRing_locUniformSpace T s B h
  let _ := P.isHuberRing_completion_locTopology T s B h
  constructor
  · intro w
    have hw : w.val ∈ spa (completedPlusSubring P S.plus T s B h) := by
      simpa only [rationalLocalizationPair_plus] using w.property
    simpa only [Set.mem_preimage, Pair.Hom.spaComap_val, toRingHom_toCompletionLocHom,
      ← spaComapLoc_val P S.plus T s B h ⟨w.val, hw⟩] using
      spaComapLoc_mem_rationalSubset P S.plus T s B h ⟨w.val, hw⟩
  · intro L _ _ _ _ _ _ _ Z a ha
    exact existsUnique_pairHom_of_forall_spaComap_mem_rationalSubset P S hP T s B h a ha

variable {V : Set (spa S.plus)} {r : S.Hom T} {g : S.Hom U} {s : U.Hom W}

/-- Restriction to a preimage is completed base change, including the prescribed
rings of integral elements. -/
theorem Represents.pushout (hr : Represents r V) (hs : Represents s (g.spaComap ⁻¹' V))
    {i : T.Hom W} (hi : i.comp r = s.comp g) : IsCompletedPushout r g i s := by
  refine IsCompletedPushout.of_existsUnique_desc hi ?_
  intro L _ _ _ _ _ _ _ Z a b hab
  have hb (y) : b.spaComap y ∈ g.spaComap ⁻¹' V := by
    change (g.spaComap ∘ b.spaComap) y ∈ V
    rw [← Pair.Hom.spaComap_comp, ← hab, Pair.Hom.spaComap_comp]
    exact hr.image _
  obtain ⟨k, hk, hk'⟩ := hs.lift L Z b hb
  refine ⟨k, ⟨?_, hk⟩, fun k' h ↦ hk' k' h.2⟩
  have ha (y) : (a.comp r).spaComap y ∈ V := by
    rw [Pair.Hom.spaComap_comp]
    exact hr.image _
  refine (hr.lift L Z _ ha).unique ?_ rfl
  rw [Pair.Hom.comp_assoc, hi, ← Pair.Hom.comp_assoc, hk, hab]

/-- Nested restrictions have the expected universal property over the larger
open. This avoids making any choice of an iterated presentation. -/
theorem Represents.relative {V' : Set (spa S.plus)} {i : T.Hom U}
    (hr : Represents r V) (hg : Represents g V') (hi : i.comp r = g) :
    Represents i (r.spaComap ⁻¹' V') := by
  constructor
  · intro y
    change (r.spaComap ∘ i.spaComap) y ∈ V'
    rw [← Pair.Hom.spaComap_comp, hi]
    exact hg.image _
  · intro L _ _ _ _ _ _ _ Z a ha
    obtain ⟨k, hk, hk'⟩ := hg.lift L Z (a.comp r) (by
      rw [Pair.Hom.spaComap_comp]
      exact ha)
    refine ⟨k, ?_, fun k' h ↦ hk' k' ?_⟩
    · refine (hr.lift L Z (a.comp r) (fun y ↦ by
        rw [Pair.Hom.spaComap_comp]; exact hr.image _)).unique ?_ rfl
      rw [Pair.Hom.comp_assoc, hi, hk]
    · change k'.comp g = a.comp r
      change k'.comp i = a at h
      rw [← hi, ← Pair.Hom.comp_assoc, h]

end ScottishEighteen.Patch
end
