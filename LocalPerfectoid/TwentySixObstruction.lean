module

public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Affinoid.Complete.Basic
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Affinoid.PairEquiv
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Adic

@[expose] public section

namespace ScottishTwentySix
open CategoryTheory TopologicalSpace TauCeti TauCeti.Huber TauCeti.ValuationSpectrum

universe u
noncomputable section


/-! # An obstruction to affinoidness by varying the plus ring

Suppose an open of Spa(A,S) contains the images of Spa(A,U) and Spa(A,V),
where S = U ∩ V. If the open is affinoid, its inclusion admits a section.
The proof uses the full Huber pair, and works for complete Hausdorff Huber rings.
-/

variable {A : Type u} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
  [IsTopologicalRing A] [CompleteSpace A] [T0Space A] [IsHuberRing A]

/-- An affinoid presentation with its choice of pair of definition. -/
abbrev model (P : PairOfDefinition A) (S : Pair A) (h : P.ringOfDefinition ≤ S.plus) :=
  presentationLimitPreAdicSpace P S.plus S.isRingOfIntegralElements.isPowerBounded_of_mem h

/-- The identity on the underlying ring with enlarged integral elements. -/
def plusMap {S T : Pair A} (h : S.plus ≤ T.plus) : S.Hom T where
  toRingHom := RingHom.id A
  continuous_toRingHom := continuous_id
  map_mem_plus _ ha := h ha

/-- The corresponding map of spectra. -/
abbrev plusComap (P : PairOfDefinition A) (S T : Pair A)
    (hP : P.ringOfDefinition ≤ S.plus) (h : S.plus ≤ T.plus)
    (ht : IsSheafyForEveryPresentation T.plus) :
    model P T (hP.trans h) ⟶ model P S hP :=
  presentationLimitPreAdicSpacePairComap P P hP (hP.trans h)
    (ht.isSheaf P (hP.trans h)) (plusMap h)

omit [IsUniformAddGroup A] [CompleteSpace A] [T0Space A] in
theorem plusComap_trans (P : PairOfDefinition A) (S T D : Pair A)
    (hP : P.ringOfDefinition ≤ S.plus) (h : S.plus ≤ T.plus) (k : T.plus ≤ D.plus)
    (ht : IsSheafyForEveryPresentation T.plus) (hd : IsSheafyForEveryPresentation D.plus) :
    plusComap P T D (hP.trans h) k hd ≫ plusComap P S T hP h ht =
      plusComap P S D hP (h.trans k) hd := by
  unfold plusComap
  rw [← presentationLimitPreAdicSpacePairComap_comp]
  congr 1
  apply Pair.Hom.ext
  rw [Pair.Hom.toRingHom_comp]
  rfl

omit [IsUniformAddGroup A] [CompleteSpace A] [T0Space A] in
theorem plusComap_mem (P : PairOfDefinition A) (S T : Pair A)
    (hP : P.ringOfDefinition ≤ S.plus) (h : S.plus ≤ T.plus)
    (ht : IsSheafyForEveryPresentation T.plus) (z : model P T (hP.trans h)) :
    ((plusComap P S T hP h ht).base z : spa S.plus).val ∈ spa T.plus := by
  rw [presentationLimitPreAdicSpacePairComap_base_apply]
  let w : spa T.plus := z
  change ((plusMap h).spaComap w).val ∈ spa T.plus
  rw [Pair.Hom.spaComap_val]
  change comap (RingHom.id A) _ ∈ spa T.plus
  simp

section Extension

variable {B : Type u} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
  [IsTopologicalRing B] [CompleteSpace B] [T0Space B] [IsHuberRing B]

/-- If this monomorphism of affinoids contains both prescribed spectra in
its image as spaces, then the monomorphism has a right inverse. -/
theorem section_of_charts (P : PairOfDefinition A) (S U V D : Pair A)
    (hP : P.ringOfDefinition ≤ S.plus)
    (hu : S.plus ≤ U.plus) (hv : S.plus ≤ V.plus) (hi : U.plus ⊓ V.plus ≤ S.plus)
    (ku : U.plus ≤ D.plus) (kv : V.plus ≤ D.plus)
    (sS : IsSheafyForEveryPresentation S.plus) (sU : IsSheafyForEveryPresentation U.plus)
    (sV : IsSheafyForEveryPresentation V.plus) (sD : IsSheafyForEveryPresentation D.plus)
    (Q : PairOfDefinition B) (T : Pair B) (hQ : Q.ringOfDefinition ≤ T.plus)
    (i : model Q T hQ ⟶ model P S hP) [Mono i]
    (f : model P U (hP.trans hu) ⟶ model Q T hQ)
    (g : model P V (hP.trans hv) ⟶ model Q T hQ)
    (hf : f ≫ i = plusComap P S U hP hu sU)
    (hg : g ≫ i = plusComap P S V hP hv sV) :
    ∃ r : model P S hP ⟶ model Q T hQ, r ≫ i = 𝟙 _ := by
  have hc : plusComap P U D (hP.trans hu) ku sD ≫ f =
      plusComap P V D (hP.trans hv) kv sD ≫ g := by
    apply (cancel_mono i).mp
    rw [Category.assoc, Category.assoc, hf, hg, plusComap_trans, plusComap_trans]
  let F := presentationLimitHomPairHom Q P T U hQ (hP.trans hu) f
  let G := presentationLimitHomPairHom Q P T V hQ (hP.trans hv) g
  let I := presentationLimitHomPairHom P Q S T hP hQ i
  have he : F.toRingHom = G.toRingHom := by
    have ht := congrArg (presentationLimitHomPairHom Q P T D hQ
      ((hP.trans hu).trans ku)) hc
    simp only [presentationLimitHomPairHom_comp, plusComap,
      presentationLimitHomPairHom_presentationLimitPreAdicSpacePairComap] at ht
    simpa only [Pair.Hom.toRingHom_comp, plusMap, RingHom.id_comp] using
      congrArg Pair.Hom.toRingHom ht
  have hinv : F.toRingHom.comp I.toRingHom = RingHom.id A := by
    have ht := congrArg (presentationLimitHomPairHom P P S U hP (hP.trans hu)) hf
    simp only [presentationLimitHomPairHom_comp, plusComap,
      presentationLimitHomPairHom_presentationLimitPreAdicSpacePairComap] at ht
    simpa only [Pair.Hom.toRingHom_comp, plusMap, RingHom.id_comp] using
      congrArg Pair.Hom.toRingHom ht
  let R : T.Hom S :=
    { toRingHom := F.toRingHom
      continuous_toRingHom := F.continuous_toRingHom
      map_mem_plus := fun b hb => hi ⟨F.map_mem_plus b hb, he.symm ▸ G.map_mem_plus b hb⟩ }
  refine ⟨presentationLimitPreAdicSpacePairComap Q P hQ hP (sS.isSheaf P hP) R, ?_⟩
  apply presentationLimitPreAdicSpace_hom_ext_pairHom P P S S hP hP (sS.isSheaf P hP)
  rw [presentationLimitHomPairHom_comp,
    presentationLimitHomPairHom_presentationLimitPreAdicSpacePairComap,
    presentationLimitHomPairHom_id]
  apply Pair.Hom.ext
  rw [Pair.Hom.toRingHom_comp, Pair.Hom.toRingHom_id]
  exact hinv

end Extension

/-- A proper open in the spectrum of a complete sheafy pair cannot be
affinoid if it contains both spectra obtained by enlarging the plus ring
to two subrings whose intersection is the original plus ring. -/
theorem not_affinoid_of_plus_intersection (P : PairOfDefinition A) (S U V D : Pair A)
    (hP : P.ringOfDefinition ≤ S.plus)
    (hu : S.plus ≤ U.plus) (hv : S.plus ≤ V.plus) (hi : U.plus ⊓ V.plus ≤ S.plus)
    (ku : U.plus ≤ D.plus) (kv : V.plus ≤ D.plus)
    (sS : IsSheafyForEveryPresentation S.plus) (sU : IsSheafyForEveryPresentation U.plus)
    (sV : IsSheafyForEveryPresentation V.plus) (sD : IsSheafyForEveryPresentation D.plus)
    (W : Opens ↥(spa S.plus))
    (hU : ∀ z : spa S.plus, z.val ∈ spa U.plus → z ∈ W)
    (hV : ∀ z : spa S.plus, z.val ∈ spa V.plus → z ∈ W)
    (hproper : ∃ z : spa S.plus, z ∉ W) :
    ¬ PreAdicSpace.isAffinoid ((model P S hP).restrict W.isOpenEmbedding) := by
  intro h
  obtain ⟨B, _, _, _, _, _, _, _, T, Q, hQ, ⟨e⟩⟩ :=
    (PreAdicSpace.isAffinoid_iff_exists_complete _).mp h
  let Y := model P S hP
  let j := Y.ofRestrict W.isOpenEmbedding
  have him : Set.range j.base = (W : Set (spa S.plus)) :=
    Opens.set_range_inclusion' (X := Y.toTopCat) W
  have h₁ : Set.range (plusComap P S U hP hu sU).base ⊆ Set.range j.base := by
    rw [him]
    rintro _ ⟨z, rfl⟩
    exact hU _ (plusComap_mem P S U hP hu sU z)
  have h₂ : Set.range (plusComap P S V hP hv sV).base ⊆ Set.range j.base := by
    rw [him]
    rintro _ ⟨z, rfl⟩
    exact hV _ (plusComap_mem P S V hP hv sV z)
  let f := PreAdicSpace.IsOpenImmersion.lift j _ h₁
  let g := PreAdicSpace.IsOpenImmersion.lift j _ h₂
  have hf : (f ≫ e.hom) ≫ e.inv ≫ j = plusComap P S U hP hu sU := by
    rw [Category.assoc, Iso.hom_inv_id_assoc]
    exact PreAdicSpace.IsOpenImmersion.lift_fac _ _ _
  have hg : (g ≫ e.hom) ≫ e.inv ≫ j = plusComap P S V hP hv sV := by
    rw [Category.assoc, Iso.hom_inv_id_assoc]
    exact PreAdicSpace.IsOpenImmersion.lift_fac _ _ _
  obtain ⟨r, hr⟩ := section_of_charts P S U V D hP hu hv hi ku kv sS sU sV sD Q T hQ
    (e.inv ≫ j) (f ≫ e.hom) (g ≫ e.hom) hf hg
  obtain ⟨z, hz⟩ := hproper
  apply hz
  have hz' : z ∈ Set.range j.base := by
    refine ⟨e.inv.base (r.base z), ?_⟩
    have he := congrArg (fun a : Y ⟶ Y => a.base z) hr
    exact he
  rw [him] at hz'
  exact hz'

end
end ScottishTwentySix
