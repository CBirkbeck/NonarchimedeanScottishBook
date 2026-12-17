module
public import LocalPerfectoid.Questions.Q25.LocalDensity
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Localization.Point

/-! # Evaluation of local pullbacks at a rational neighbourhood -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Local

open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum Function

open CategoryTheory Topology TopologicalSpace UniformSpace
open TauCeti.Huber.PairOfDefinition
open ScottishTwentyOne.Tilde

variable {A : Type} [NormedCommRing A] [IsUltrametricDist A] [CompleteSpace A] [IsTateRing A]
    {B : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [CompleteSpace B] [T2Space B] [IsTateRing B]
    (S : Pair B) (hs : IsSheafyForEveryPresentation S.plus)
    (Q : PairOfDefinition B) (hQ : Q.ringOfDefinition ≤ S.plus)
    (P : PairOfDefinition A)

include hQ in
theorem section_point (p : Q.Presentation) (hp : IsOpen (Ideal.span (p.num : Set B) : Set B))
    (y : spa S.plus) (hy : y ∈ spaBasicOpen S.plus p.num p.den) :
    let U := spaBasicOpen S.plus p.num p.den
    ∃ w : Spv (LocalSections S Q U), w.IsContinuous ∧ comap (coeff S Q U) w = y.val := by
  let U := spaBasicOpen S.plus p.num p.den
  let L := Localization.Away p.den
  let d := p.hasDenominatorPower
  let := Q.locUniformSpace p.num p.den L d
  have := Q.isUniformAddGroup_locUniformSpace p.num p.den L d
  have := Q.isTopologicalRing_locUniformSpace p.num p.den L d
  let e := presentationLimitRationalIso S.plus S.isRingOfIntegralElements.isPowerBounded_of_mem p hp
  let l := completionLocObj_obj Q p.num p.den L d
  let v : (LocalSections S Q U).obj ⟶ TopCommRingCat.of (Completion L) := e.hom.hom ≫ eqToHom l
  let z := (spaCompletedLocalizationHomeomorph Q S.plus hQ p.num p.den _ d).symm
    ⟨y, mem_spaBasicOpen.mp hy⟩
  have hz := spaCompletedLocalizationHomeomorph_apply Q S.plus hQ p.num p.den _ d z
  have hz' : comap (Q.toCompletionLoc p.num p.den L d) z.val = y.val := by
    unfold z at hz
    rw [Homeomorph.apply_symm_apply] at hz
    have h := congrArg (fun x ↦ x.val.val) hz
    simp only [spaLocToRationalSubset_val, spaComapLoc_val] at h
    exact h.symm
  refine ⟨comap v.val z.val, IsContinuous.comap v.property ((mem_spa_iff _ _).mp z.property).1, ?_⟩
  rw [ValuationSpectrum.comap_comap, ← hz']
  have hk : toPresentationLimit (P := Q) S.plus U ≫ e.hom = p.toCompletionLocObjHom := by
    unfold e
    rw [presentationLimitRationalIso_hom, toPresentationLimit_comp_πToPresentation]
  have hv : eqToHom (CompleteSeparatedTopCommRingCat.of_obj B).symm ≫
      (toPresentationLimit (P := Q) S.plus U).hom ≫ v =
      (⟨Q.toCompletionLoc p.num p.den L d, Q.continuous_toCompletionLoc p.num p.den L d⟩ :
        TopCommRingCat.of B ⟶ TopCommRingCat.of (Completion L)) := by
    unfold v
    rw [← Category.assoc (toPresentationLimit _ _).hom e.hom.hom,
      ← ObjectProperty.FullSubcategory.comp_hom, hk, Presentation.toCompletionLocObjHom_hom]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp,
      Category.comp_id]
    rfl
  exact congrArg (fun f ↦ comap f.val z.val) hv

section Pull
variable (φ : A →+* B) (hc : Continuous φ)
    (hp : ∀ a ∈ powerBoundedSubring A, φ a ∈ S.plus)
    {V W : Opens (Space A)} {U : Opens (spa S.plus)}
    (h : ⊤ ≤ (Opens.map (spaComapTopHom φ hc hp)).obj V)
    (hWV : W ≤ V) (hU : U ≤ (Opens.map (spaComapTopHom φ hc hp)).obj W)

omit [CompleteSpace A] in
include hWV in
theorem restrict_pull (b : B) (hb : coeff S Q ⊤ b ∈ Set.range (pull S hs Q hQ P φ hc hp h)) :
    coeff S Q U b ∈ Set.range (pull S hs Q hQ P φ hc hp hU) := by
  obtain ⟨s, hs'⟩ := hb
  refine ⟨(presentationLimitMap (P := P) hWV).hom.val s, ?_⟩
  let h' : U ≤ ⊤ := le_top
  let m := presentationLimitComap (P := P) (P' := Q) φ hc hp
    S.isRingOfIntegralElements.isPowerBounded_of_mem (hs.isSheaf Q hQ)
  have hnat : presentationLimitMap hWV ≫ m W ≫ presentationLimitMap hU =
      (m V ≫ presentationLimitMap h) ≫ presentationLimitMap h' := by
    unfold m
    rw [presentationLimitMap_comp_presentationLimitComap_assoc, presentationLimitMap_comp,
      Category.assoc, presentationLimitMap_comp]
  have hb' : (presentationLimitMap h').hom.val (coeff S Q ⊤ b) = coeff S Q U b := by
    have eq := congrArg (fun f ↦ eqToHom (CompleteSeparatedTopCommRingCat.of_obj B).symm ≫ f.hom)
      (toPresentationLimit_comp_presentationLimitMap (P := Q) S.plus h')
    exact congrArg (fun f ↦ f.val b) eq
  exact (congrArg (fun f ↦ f.hom.val s) hnat).trans
    ((congrArg (presentationLimitMap h').hom.val hs').trans hb')
end Pull

end ScottishTwentyFive.Eventual.Local
end
