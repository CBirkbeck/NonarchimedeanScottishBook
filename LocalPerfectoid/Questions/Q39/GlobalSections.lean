module

public import LocalPerfectoid.Questions.Q39.GlobalFunctions
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.Stalk.GlobalSections
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.Plus.Basic

/-! # Global integral sections of the adic presheaf

Compare unaugmented degree zero of the chart complex with the integral
sections on the whole adic spectrum of a complete separated ring.
-/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts.Global
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum CategoryTheory TopologicalSpace
variable {B : Type*} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
  [IsTopologicalRing B] [CompleteSpace B] [T0Space B]
  (P : PairOfDefinition B) (R : Subring B)
  (hR : ∀ ⦃a⦄, a ∈ R → IsPowerBounded a) (hP : P.ringOfDefinition ≤ R)

abbrev RingSections := (presentationLimitPresheafInCommRingCat P R).obj (Opposite.op ⊤)

def globalMap : CommRingCat.of B ⟶ RingSections P R :=
  (forget₂ _root_.TopCommRingCat CommRingCat).map
      (eqToHom (CompleteSeparatedTopCommRingCat.of_obj B).symm) ≫
    (TopCommRingCat.isCompleteSeparated.ι ⋙ forget₂ TopCommRingCat CommRingCat).map
      (toPresentationLimit (P := P) R ⊤) ≫
    eqToHom (presentationLimitPresheafInCommRingCat_obj P R (Opposite.op ⊤)).symm

include hR in
theorem global_iso : IsIso (globalMap P R) := by
  have := isIso_toPresentationLimit_top (P := P) R hR
  let e : CommRingCat.of B ≅ RingSections P R :=
    (forget₂ _root_.TopCommRingCat CommRingCat).mapIso
        (eqToIso (CompleteSeparatedTopCommRingCat.of_obj B).symm) ≪≫
      (TopCommRingCat.isCompleteSeparated.ι ⋙ forget₂ TopCommRingCat CommRingCat).mapIso
        (asIso (toPresentationLimit (P := P) R ⊤)) ≪≫
      eqToIso (presentationLimitPresheafInCommRingCat_obj P R (Opposite.op ⊤)).symm
  exact e.isIso_hom

theorem plus_iff (b : B) :
    globalMap P R b ∈ presentationLimitPlusSubring hR hP ⊤ ↔
      ∀ x : spa R, x.val.toValuativeRel.vle b 1 := by
  rw [mem_presentationLimitPlusSubring_iff]
  refine forall_congr' fun x ↦ ?_
  rw [← comap_presentationLimitGlobalGerm P R hR hP x, comap_vle, map_one,
    presentationLimitGlobalGerm_def]
  exact ⟨fun h ↦ h (Opens.mem_top x), fun h _ ↦ h⟩

variable {P R} {π : R} (hπ : IsPseudoUniformizer (π : B))
variable {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
  (f : α → R) (hf : Admissible f π)

/-- The map from unaugmented chart degree zero to actual integral sections. -/
def toGlobal : closed f 1 →+ (presentationLimitPlusSubring hR hP ⊤) where
  toFun z := ⟨globalMap P R (value f hπ.isUnit hf z),
    (plus_iff P R hR hP _).mpr (bounded f hπ.isUnit hf (represents_value ..))⟩
  map_zero' := by
    apply Subtype.ext
    change globalMap P R (value f hπ.isUnit hf 0) = 0
    rw [map_zero, map_zero]
  map_add' z y := by
    apply Subtype.ext
    change globalMap P R (value f hπ.isUnit hf (z + y)) =
      globalMap P R (value f hπ.isUnit hf z) + globalMap P R (value f hπ.isUnit hf y)
    rw [map_add, map_add]

theorem toGlobal_injective : Function.Injective (toGlobal hR hP hπ f hf) := by
  have := global_iso P R hR
  intro z z' he
  have e : value f hπ.isUnit hf z = value f hπ.isUnit hf z' :=
    (ConcreteCategory.bijective_of_isIso (globalMap P R)).1 (congrArg Subtype.val he)
  apply section_unique f (represents_value f hπ.isUnit hf z)
  rw [e]
  exact represents_value ..

theorem toGlobal_smul (r : R) (z : closed f 1) :
    (toGlobal hR hP hπ f hf (r • z)).val =
      globalMap P R r * (toGlobal hR hP hπ f hf z).val := by
  change globalMap P R (value f hπ.isUnit hf (r • z)) = _
  rw [map_smul, Subring.smul_def, smul_eq_mul, map_mul]
  rfl

theorem toGlobal_natural (h : β → R) (hg : Admissible (combine f h) π)
    (z : closed f 1) :
    toGlobal hR hP hπ (combine f h) hg ⟨_, restrict_closed f h z⟩ =
      toGlobal hR hP hπ f hf z := by
  apply Subtype.ext
  exact congrArg (fun b : B ↦ globalMap P R b)
    (scalar_unique (combine f h) hπ.isUnit hg (represents_value ..)
      (represents_restrict f h (represents_value ..)))

/-- Each global integral section is obtained at denominator one, on a
single admissible blowup. No reducedness or noetherianity is required. -/
theorem toGlobal_surjective (s : presentationLimitPlusSubring hR hP ⊤) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (g : ι → R) (hg : Admissible g π)
      (x : cycles g 1 1), toGlobal hR hP hπ g hg (realize g 1 1 x) = s := by
  have := global_iso P R hR
  obtain ⟨b, hb⟩ := (ConcreteCategory.bijective_of_isIso (globalMap P R)).2 s.val
  have ho : IsOpen (R : Set B) := AddSubgroup.isOpen_of_mem_nhds R.toAddSubgroup
    (Filter.mem_of_superset (P.isOpen_ringOfDefinition.mem_nhds P.ringOfDefinition.zero_mem) hP)
  have : IsHuberRing B := ⟨⟨P⟩⟩
  have hi : IsIntegral R (b : B) := by
    apply isIntegral_of_forall_continuous_valuation_le_one ho
    have hb' : globalMap P R b ∈ presentationLimitPlusSubring hR hP ⊤ := hb.symm ▸ s.property
    exact fun v hv hv' ↦ (plus_iff P R hR hP b).mp hb' ⟨v, (mem_spa_iff ..).mpr ⟨hv, hv'⟩⟩
  obtain ⟨ι, hι, hn, g, hg, x, hx⟩ := of_integral ho hπ hi
  refine ⟨ι, hι, hn, g, hg, x, Subtype.ext ?_⟩
  change globalMap P R (value g hπ.isUnit hg (realize g 1 1 x)) = _
  rw [scalar_unique g hπ.isUnit hg (represents_value ..) hx]
  exact hb

end ScottishThirtyNine.Charts.Global
end
