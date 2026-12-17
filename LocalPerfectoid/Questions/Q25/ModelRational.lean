module
public import LocalPerfectoid.Questions.Q25.ModelGraph
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.StableUniform

/-! # Valuative lattices on rational sections -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Model

open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum Function

open Topology TopologicalSpace UniformSpace CategoryTheory Filter
open ScottishTwentyOne.Tilde ScottishTwentyFive.Eventual.Local

open TauCeti.Huber.PairOfDefinition

variable {B C : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [CompleteSpace B] [T2Space B] [IsTateRing B]
    [CommRing C] [UniformSpace C] [IsUniformAddGroup C]
    [IsTopologicalRing C] [CompleteSpace C] [T2Space C] [IsTateRing C]
    (R : Pair C) (S : Pair B)

variable (Q : PairOfDefinition B) (hQ : Q.ringOfDefinition ≤ S.plus)

include hQ in
/-- The valuation test on the rational localization reads the inequalities
of fractions directly on the corresponding open of the base. -/
theorem rational_bounds {U : Opens (spa S.plus)} (hU : U ∈ spaRationalOpens S.plus) :
    ∃ (D : Type) (_ : CommRing D) (_ : UniformSpace D) (_ : IsUniformAddGroup D)
      (_ : IsTopologicalRing D) (_ : IsTateRing D) (T : Pair D)
      (g : LocalSections S Q U →+* D), IsInducing g ∧ (IsStablyUniform B → IsUniform D) ∧
        ∀ z a b, IsUnit (coeff S Q U b) → z * coeff S Q U b = coeff S Q U a →
          (g z ∈ T.plus ↔ ∀ y ∈ U, y.val.valuation a ≤ y.val.valuation b) := by
  obtain ⟨F, s, hF, rfl⟩ := mem_spaRationalOpens_iff_exists_spaBasicOpen.mp hU
  let U := spaBasicOpen S.plus F s
  let L := Localization.Away s
  let d := Q.hasDenominatorPower_of_isOpen_span F s L hF
  let p : Q.Presentation := ⟨F, s, d⟩
  let := Q.locUniformSpace F s L d
  have := Q.isUniformAddGroup_locUniformSpace F s L d
  have := Q.isTopologicalRing_locUniformSpace F s L d
  have := Q.isTateRing_completion_locTopology_of_isTateRing F s L d
  let T : Pair (Completion L) := ⟨_, Q.isRingOfIntegralElements_completedPlusSubring S.plus
    (fun j _ ↦ hQ j.property) S.isRingOfIntegralElements.isPowerBounded_of_mem F s L d⟩
  let e := presentationLimitRationalIso S.plus S.isRingOfIntegralElements.isPowerBounded_of_mem p hF
  let l := completionLocObj_obj Q F s L d
  let v : (LocalSections S Q U).obj ⟶ TopCommRingCat.of (Completion L) := e.hom.hom ≫ eqToHom l
  refine ⟨Completion L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    T, v.val, ?_, ?_, ?_⟩
  · let e' := (TopCommRingCat.isCompleteSeparated.ι.mapIso e) ≪≫ eqToIso l
    exact (TopCat.homeoOfIso ((forget₂ TopCommRingCat TopCat).mapIso e')).isInducing
  · intro h
    have := Q.isStablyUniform_completion_locTopology F s L d hF
    exact IsStablyUniform.isUniform
  have hk : toPresentationLimit (P := Q) S.plus U ≫ e.hom = p.toCompletionLocObjHom := by
    unfold e
    rw [presentationLimitRationalIso_hom, toPresentationLimit_comp_πToPresentation]
  have hv : eqToHom (CompleteSeparatedTopCommRingCat.of_obj B).symm ≫
      (toPresentationLimit (P := Q) S.plus U).hom ≫ v =
      (⟨Q.toCompletionLoc F s L d, Q.continuous_toCompletionLoc F s L d⟩ :
        TopCommRingCat.of B ⟶ TopCommRingCat.of (Completion L)) := by
    unfold v
    rw [← Category.assoc (toPresentationLimit _ _).hom e.hom.hom,
      ← ObjectProperty.FullSubcategory.comp_hom, hk, Presentation.toCompletionLocObjHom_hom]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp,
      Category.comp_id]
    rfl
  have hf (a : B) : v.val (coeff S Q U a) = Q.toCompletionLoc F s L d a :=
    congrArg (fun f ↦ f.val a) hv
  intro z a b hb he
  let E := spaCompletedLocalizationHomeomorph Q S.plus hQ F s L d
  have h (w : spa T.plus) : w.val.valuation (v.val z) ≤ w.val.valuation 1 ↔
      (E w).val.val.valuation a ≤ (E w).val.val.valuation b := by
    have hh := congrArg (fun x ↦ x.val.val)
      (spaCompletedLocalizationHomeomorph_apply Q S.plus hQ F s L d w)
    simp only [spaLocToRationalSubset_val, spaComapLoc_val] at hh
    rw [show (E w).val.val = ValuationSpectrum.comap (Q.toCompletionLoc F s L d) w.val from hh,
      valuation_le_iff _ a b, comap_vle, ← valuation_le_iff, ← hf, ← hf, ← he, map_mul, map_mul,
      map_one]
    have hp := pos_of_ne_zero ((hb.map v.val).map w.val.valuation).ne_zero
    exact (mul_le_mul_iff_left₀ hp).symm.trans (by rw [one_mul])
  constructor
  · intro hz y hy
    obtain ⟨w, hw⟩ := E.surjective ⟨y, mem_spaBasicOpen.mp hy⟩
    have hw' := (h w).mp ((valuation_le_iff _ _ _).mpr (((mem_spa_iff _ _).mp w.property).2 _ hz))
    rwa [hw] at hw'
  · intro hz
    exact T.isRingOfIntegralElements.mem_of_forall_vle_one fun w hw ↦
      (valuation_le_iff _ _ _).mp
      ((h ⟨w, hw⟩).mpr (hz _ (mem_spaBasicOpen.mpr (E ⟨w, hw⟩).property)))

variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [CompleteSpace A] [T0Space A] [IsTateRing A]

theorem fraction_dense (D : Pair A) (P : PairOfDefinition A) (T : Finset A) (s : A)
    (hT : IsOpen (Ideal.span (T : Set A) : Set A)) :
    let U := spaBasicOpen D.plus T s
    IsUnit (coeff D P U s) ∧ Dense
      {x : LocalSections D P U | ∃ n : ℕ, ∃ a, x * coeff D P U s ^ n = coeff D P U a} := by
  let U := spaBasicOpen D.plus T s
  let S := Localization.Away s
  let d := P.hasDenominatorPower_of_isOpen_span T s S hT
  let p : P.Presentation := ⟨T, s, d⟩
  let := P.locUniformSpace T s S d
  have := P.isUniformAddGroup_locUniformSpace T s S d
  have := P.isTopologicalRing_locUniformSpace T s S d
  let e := presentationLimitRationalIso D.plus
    D.isRingOfIntegralElements.isPowerBounded_of_mem p hT
  let l := completionLocObj_obj P T s S d
  let v : TopCommRingCat.of (Completion S) ⟶ (LocalSections D P U).obj := eqToHom l.symm ≫ e.inv.hom
  have hsur : Function.Surjective v.val :=
    (ConcreteCategory.bijective_of_isIso e.inv).2.comp
      (ConcreteCategory.bijective_of_isIso (eqToHom l.symm)).2
  apply fractions_completion (S := S) v.val v.property hsur
  have key : toPresentationLimit (P := P) D.plus U ≫ e.hom =
      p.toCompletionLocObjHom := by
    unfold e
    rw [presentationLimitRationalIso_hom, toPresentationLimit_comp_πToPresentation]
  have eq : (⟨P.toCompletionLoc T s S d, P.continuous_toCompletionLoc T s S d⟩ :
      TopCommRingCat.of A ⟶ TopCommRingCat.of (Completion S)) ≫ v =
      eqToHom (CompleteSeparatedTopCommRingCat.of_obj A).symm ≫
        (toPresentationLimit (P := P) D.plus U).hom := by
    have hk := ((Iso.comp_inv_eq e).mpr key.symm).symm
    rw [hk, ObjectProperty.FullSubcategory.comp_hom,
      Presentation.toCompletionLocObjHom_hom]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rfl
  intro a
  rw [← P.toCompletionLoc_apply T s S d a]
  exact congrArg (fun f ↦ f.val a) eq

end ScottishTwentyFive.Eventual.Model
end
