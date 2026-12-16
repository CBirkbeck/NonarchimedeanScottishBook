module
public import LocalPerfectoid.Questions.Q20.ShellPB
public import LocalPerfectoid.Questions.Q09.Realize

/-! # Canonical complete sections and their pointwise universal property -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell.Regions
open TauCeti TauCeti.Huber TauCeti.Huber.PairOfDefinition TauCeti.ValuationSpectrum
open ScottishNine.LaurentTree ScottishNine.Branch CategoryTheory Filter Topology
open scoped TauCeti.TopCommRingCat

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 260000

variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [CompleteSpace A] [T0Space A] [IsTateRing A] {P : PairOfDefinition A}

section
variable {B : Type} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsTateRing B]

/-- A rational model over A represented by its adic domain and its structure map. -/
structure Model (U : Set (spa (powerBoundedSubring A))) (j : A →+* B) : Prop where
  cont : Continuous j
  image : ∀ y : spa (powerBoundedSubring B), pull cont y ∈ U
  extend : ∀ (R : Type) [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
    [IsTopologicalRing R] [IsTateRing R] [CompleteSpace R] [T2Space R] (ρ : A →+* R)
    (hc : Continuous ρ), (∀ y : spa (powerBoundedSubring R), pull hc y ∈ U) →
      ∃! k : B →+* R, Continuous k ∧ k.comp j = ρ

omit [IsUniformAddGroup A] [CompleteSpace A] [T0Space A] in
private lemma transport {X Y : TopCommRingCat} [IsTateRing X] [IsTateRing Y]
    (e : X = Y) {U : Set (spa (powerBoundedSubring A))} {j : A →+* X}
    (h : Model U ((eqToHom e).val.comp j)) : Model U j := by
  subst Y
  exact h

end

/-- The canonical completed rational localization is a Tate ring. -/
scoped instance sections_tate (p : P.Presentation) : IsTateRing (sections p) := by
  let S := Localization.Away p.den
  let h := p.hasDenominatorPower
  let := P.locUniformSpace p.num p.den S h
  have := P.isUniformAddGroup_locUniformSpace p.num p.den S h
  have := P.isTopologicalRing_locUniformSpace p.num p.den S h
  change IsTateRing (P.completionLocObj p.num p.den S h).obj
  rw [completionLocObj_obj]
  exact P.isTateRing_completion_locTopology_of_isTateRing p.num p.den S h

/-- A map into a complete Tate ring factors uniquely if its adic image lies in this domain. -/
theorem model (p : P.Presentation) :
    Model (domain (powerBoundedSubring A) p) (sectionMap p) := by
  let S := Localization.Away p.den
  let h := p.hasDenominatorPower
  let := P.locUniformSpace p.num p.den S h
  have := P.isUniformAddGroup_locUniformSpace p.num p.den S h
  have := P.isTopologicalRing_locUniformSpace p.num p.den S h
  have := P.isTateRing_completion_locTopology_of_isTateRing p.num p.den S h
  let e := completionLocObj_obj P p.num p.den S h
  have ht : eqToHom (CompleteSeparatedTopCommRingCat.of_obj A).symm ≫
      p.toCompletionLocObjHom.hom ≫ eqToHom e =
      (⟨P.toCompletionLoc p.num p.den S h, P.continuous_toCompletionLoc p.num p.den S h⟩ :
        TopCommRingCat.of A ⟶ TopCommRingCat.of (UniformSpace.Completion S)) := by
    unfold e
    rw [Presentation.toCompletionLocObjHom_hom]
    simp only [Category.assoc,eqToHom_trans_assoc,eqToHom_trans,eqToHom_refl,Category.id_comp,
      Category.comp_id]
    rfl
  have he : (eqToHom e).val.comp (sectionMap p) = P.toCompletionLoc p.num p.den S h :=
    congrArg Subtype.val ht
  apply transport e
  rw [he]
  refine ⟨P.continuous_toCompletionLoc p.num p.den S h,?_,?_⟩
  · intro y
    have hl := P.completedPlusSubring_le_powerBoundedSubring (powerBoundedSubring A)
      (fun _ hx ↦ mem_powerBoundedSubring.mp hx) p.num p.den S h
    let y' : spa (P.completedPlusSubring (powerBoundedSubring A) p.num p.den S h) :=
      ⟨y.val,(mem_spa_iff _ _).mpr ⟨((mem_spa_iff _ _).mp y.property).1,
        fun a ha ↦ ((mem_spa_iff _ _).mp y.property).2 a (hl ha)⟩⟩
    have hy := spaComapLoc_mem_rationalSubset P _ p.num p.den S h y'
    rw [spaComapLoc_val] at hy
    exact hy
  · intro R _ _ _ _ _ _ _ ρ hc hm
    exact existsUnique_continuous_ringHom_of_forall_comap_mem_rationalSubset P
      (powerBoundedSubring A) p.num p.den S h (powerBoundedSubring R)
      (isRingOfIntegralElements_powerBoundedSubring R) hc.continuousAt (fun w hw ↦ hm ⟨w,hw⟩)

end ScottishTwenty.Shell.Regions
end
