module

public import LocalPerfectoid.Questions.Q26.TwentySixGeometry
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.GlobalSections
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Sheaf

@[expose] public section

namespace ScottishTwentySix
open CategoryTheory TopologicalSpace TauCeti TauCeti.Huber TauCeti.ValuationSpectrum
  TauCeti.Huber.PairOfDefinition TauCeti.Perfectoid

universe u
noncomputable section

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {P : PairOfDefinition K} (S : Pair K)

/-- On a nonempty rational domain in the adic spectrum of a complete field,
the denominator is invertible and all fractions are power-bounded already.
The universal property therefore gives the inverse to the completion map. -/
theorem isIso_scalar_rational (p : Presentation P)
    (z : spa S.plus) (hz : z ∈ spaBasicOpen S.plus p.num p.den) :
    IsIso p.toCompletionLocObjHom := by
  rcases p with ⟨T, s, hd⟩
  change z ∈ spaBasicOpen S.plus T s at hz
  obtain ⟨-, h, hs⟩ := (mem_rationalSubset_iff _ _ _ _).mp (mem_spaBasicOpen.mp hz)
  have hu : IsUnit ((RingHom.id K) s) := isUnit_iff_ne_zero.mpr (by
    intro he
    change s = 0 at he
    exact hs (by rw [← valuation_le_iff, he]))
  have hb : ∀ t ∈ T, IsPowerBounded ((RingHom.id K) t * ↑hu.unit⁻¹) := by
    intro t ht
    rw [isPowerBounded_iff_norm_le_one, Units.val_inv_eq_inv_val, hu.unit_spec, ← div_eq_mul_inv,
      norm_div, div_le_one (norm_pos_iff.mpr hu.ne_zero)]
    exact norm_le_of_spa_le z ((valuation_le_iff _ _ _).mpr (h t ht))
  let _ := locUniformSpace P T s (Localization.Away s) hd
  let _ := isUniformAddGroup_locUniformSpace P T s (Localization.Away s) hd
  let _ := isTopologicalRing_locUniformSpace P T s (Localization.Away s) hd
  obtain ⟨g, ⟨hg, hg'⟩, -⟩ := existsUnique_continuous_ringHom_completion_locTopology
    P T s _ hd (φ := RingHom.id K) continuousAt_id hu hb
  let F : TopCommRingCat.of K ⟶
      TopCommRingCat.of (UniformSpace.Completion (Localization.Away s)) :=
    ⟨_, continuous_toCompletionLoc P T s _ hd⟩
  let G : TopCommRingCat.of (UniformSpace.Completion (Localization.Away s)) ⟶
      TopCommRingCat.of K := ⟨g, hg⟩
  have hFG : F ≫ G = 𝟙 _ := Subtype.ext hg'
  have hGF : G ≫ F = 𝟙 _ := Subtype.ext <|
    eq_id_of_comp_toCompletionLoc_eq_self P T s _ hd
      ((P.toCompletionLoc T s _ hd).comp g)
      ((continuous_toCompletionLoc P T s _ hd).comp hg)
      (by rw [RingHom.comp_assoc, hg', RingHom.comp_id])
  refine ⟨ObjectProperty.homMk
    (eqToHom (completionLocObj_obj P T s _ hd) ≫ G ≫
      eqToHom (CompleteSeparatedTopCommRingCat.of_obj K).symm), ?_, ?_⟩ <;>
    apply InducedCategory.hom_ext <;>
    rw [ObjectProperty.FullSubcategory.comp_hom, Presentation.toCompletionLocObjHom_hom]
  · change (eqToHom _ ≫ F ≫ eqToHom _) ≫ eqToHom _ ≫ G ≫ eqToHom _ = 𝟙 _
    simp [reassoc_of% hFG]
  · change (eqToHom _ ≫ G ≫ eqToHom _) ≫ eqToHom _ ≫ F ≫ eqToHom _ = 𝟙 _
    simp [reassoc_of% hGF]

theorem isIso_scalar_basis {W : Opens ↥(spa S.plus)} (i : PresentationIndex (P := P) S.plus W)
    (z : spa S.plus) (hz : z ∈ spaBasicOpen S.plus i.pres.num i.pres.den) :
    IsIso (toPresentationLimit (P := P) S.plus (spaBasicOpen S.plus i.pres.num i.pres.den)) := by
  have := isIso_scalar_rational S i.pres z hz
  rw [← toCompletionLocObjHom_comp_presentationLimitRationalIso_inv S.plus
    S.isRingOfIntegralElements.isPowerBounded_of_mem i.pres i.isOpen_span]
  infer_instance

private theorem ext_nonempty_basis (hP : P.ringOfDefinition ≤ S.plus)
    {V : Opens ↥(spa S.plus)} {X : CompleteSeparatedTopCommRingCat.{u}}
    {f g : X ⟶ presentationLimit (P := P) S.plus V}
    (h : ∀ i : PresentationIndex (P := P) S.plus V, ∀ z ∈ spaBasicOpen S.plus i.pres.num i.pres.den,
      f ≫ presentationLimitMap i.le_open = g ≫ presentationLimitMap i.le_open) :
    f = g := by
  let I := {i : PresentationIndex (P := P) S.plus V //
    ∃ z, z ∈ spaBasicOpen S.plus i.pres.num i.pres.den}
  rw [← cancel_mono (eqToHom (presentationLimitPresheaf_obj P S.plus (Opposite.op V)).symm)]
  refine Presheaf.IsSheaf.hom_ext_ofArrows ((Data.sheaf S).isSheaf P hP)
    (fun i : I ↦ homOfLE i.val.le_open) ?_ fun i ↦ ?_
  · intro z hz
    obtain ⟨i, hi⟩ := exists_presentationIndex_mem (P := P) hz
    exact ⟨_, homOfLE i.le_open, Sieve.ofArrows_mk _ _ (⟨i, z, hi⟩ : I), hi⟩
  · obtain ⟨z, hz⟩ := i.property
    simp only [presentationLimitPresheaf_map, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
    rw [← Category.assoc, h i.val z hz, Category.assoc]

/-- The analytic functions on any nonempty open of `Spa(K,S⁺)` are exactly
the constants in `K`, with their original topology. -/
theorem isIso_scalar (hP : P.ringOfDefinition ≤ S.plus) (V : Opens ↥(spa S.plus))
    (hV : Nonempty V) : IsIso (toPresentationLimit (P := P) S.plus V) := by
  obtain ⟨z, hz⟩ := hV
  obtain ⟨i, hi⟩ := exists_presentationIndex_mem (P := P) hz
  let W := spaBasicOpen S.plus i.pres.num i.pres.den
  have isoW : IsIso (toPresentationLimit (P := P) S.plus W) := isIso_scalar_basis S i z hi
  refine ⟨presentationLimitMap i.le_open ≫ inv (toPresentationLimit (P := P) S.plus W), ?_, ?_⟩
  · rw [← Category.assoc, toPresentationLimit_comp_presentationLimitMap, IsIso.hom_inv_id]
  · apply ext_nonempty_basis S hP
    intro j w hw
    let U := spaBasicOpen S.plus j.pres.num j.pres.den
    have het : generic S ∈ W ⊓ U := ⟨generic_mem z hi, generic_mem w hw⟩
    obtain ⟨k, hk⟩ := exists_presentationIndex_mem (P := P) het
    have := isIso_scalar_basis S j w hw
    have := isIso_scalar_basis S k (generic S) hk
    have hku := k.le_open.trans inf_le_right
    have hkw := k.le_open.trans inf_le_left
    have isoKU : IsIso (presentationLimitMap (P := P) hku) := by
      have : IsIso (toPresentationLimit (P := P) S.plus U ≫ presentationLimitMap hku) := by
        rw [toPresentationLimit_comp_presentationLimitMap]
        infer_instance
      exact IsIso.of_isIso_comp_left (toPresentationLimit S.plus U) _
    rw [← cancel_mono (presentationLimitMap (P := P) hku)]
    simp only [Category.assoc, Category.id_comp, presentationLimitMap_comp,
      toPresentationLimit_comp_presentationLimitMap]
    rw [← toPresentationLimit_comp_presentationLimitMap S.plus hkw,
      IsIso.inv_hom_id_assoc, presentationLimitMap_comp]

theorem restriction_iso (hP : P.ringOfDefinition ≤ S.plus) (U V : Opens ↥(spa S.plus))
    (i : U ⟶ V) (hU : Nonempty U) :
    IsIso ((presentationLimitPresheaf P S.plus).map i.op) := by
  have hV : Nonempty V := hU.map (fun z => ⟨z.val, leOfHom i z.property⟩)
  have := isIso_scalar S hP V hV
  have := isIso_scalar S hP U hU
  have : IsIso (toPresentationLimit (P := P) S.plus V ≫ presentationLimitMap (leOfHom i)) := by
    rw [toPresentationLimit_comp_presentationLimitMap]
    infer_instance
  have := IsIso.of_isIso_comp_left (toPresentationLimit (P := P) S.plus V)
    (presentationLimitMap (leOfHom i))
  rw [presentationLimitPresheaf_map]
  infer_instance

/-- The ordinary structure sheaf of the adic space. -/
def structureSheaf (X : PreAdicSpace.{u}) (hX : X.isAdic) :
    TopCat.Sheaf CommRingCat.{u} X.toTopCat :=
  ⟨X.toRingPresheafedSpace.presheaf, Presheaf.isSheaf_comp_of_isSheaf _ _ _ hX.isSheafy⟩

theorem Data.restriction_iso (d : Data K) (U V : Opens d.space) (i : U ⟶ V) (hU : Nonempty U) :
    IsIso ((structureSheaf d.space d.adic).obj.map i.op) := by
  let W : Opens (model d.pod d.S d.pod_le) := d.locus
  let F := W.isOpenEmbedding.functor
  have h : Nonempty (F.obj U) := by
    obtain ⟨z, hz⟩ := hU
    exact ⟨⟨z.val, z, hz, rfl⟩⟩
  have hres : IsIso ((presentationLimitPresheaf d.pod d.S.plus).map (F.map i).op) :=
    ScottishTwentySix.restriction_iso d.S d.pod_le (F.obj U) (F.obj V) (F.map i) h
  exact (TopCommRingCat.isCompleteSeparated.ι ⋙ forget₂ TopCommRingCat CommRingCat).map_isIso
    ((presentationLimitPresheaf d.pod d.S.plus).map (F.map i).op)

end
end ScottishTwentySix
