module
public import LocalPerfectoid.Questions.Q20.ShellLocus
public import TauCeti.RingTheory.Valuation.Continuous.TopologicallyNilpotent
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Localization.Point
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.Rational.Basic

/-! # Detection of power-bounded elements on rational presentations -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell.Regions

open TauCeti TauCeti.Huber TauCeti.Huber.PairOfDefinition TauCeti.ValuationSpectrum
open CategoryTheory UniformSpace Topology ScottishNine.LaurentTree

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 260000

variable {A : Type} [CommRing A]

section
variable [TopologicalSpace A] [IsTopologicalRing A]

omit [IsTopologicalRing A] in
/-- Push a power-boundedness test back along a lift of a valuation. The
single factor π is important for points of higher rank. -/
lemma vle_scaled {B : Type} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]
    (f : A →+* B) (hf : Continuous f)
    (w : Spv B) (hw : w.IsContinuous) {π x : A} (hπ : IsTopologicallyNilpotent π)
    (hx : IsPowerBounded (f x)) (m : ℕ) :
    (comap f w).toValuativeRel.vle (π * x^m) 1 := by
  rw [comap_vle,map_mul,map_pow,map_one,mul_comm]
  apply (valuation_le_iff _ _ _).mp
  rw [map_one]
  exact (((isContinuous_def _).mp hw).lt_one_of_isTopologicallyNilpotent
    ((hx.pow m).isTopologicallyNilpotent_mul (hπ.map hf))).le

lemma closed_lift (v : Spv A) (hv : v.IsContinuous) {d : A} (hd : v.valuation d = 0) :
    let I := (Ideal.span {d}).radical.closure
    ∃ w : Spv (A ⧸ I), w.IsContinuous ∧ comap (Ideal.Quotient.mk I) w = v := by
  intro I
  have h : Ideal.span {d} ≤ v.supp := by
    rw [Ideal.span_singleton_le_iff_mem,supp_eq_valuation_supp,Valuation.mem_supp_iff]
    exact hd
  have h' : I ≤ v.supp := by
    exact closure_minimal ((show v.supp.IsPrime by infer_instance).radical_le_iff.mpr h) hv.isClosed_supp
  exact ⟨quotientLift I h',hv.quotientLift I h',comap_quotientLift I h'⟩

end

variable [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A] [CompleteSpace A]
    [T0Space A] {P : PairOfDefinition A}

/-- Tau Ceti's complete separated ring on a rational presentation. -/
abbrev sections (p : P.Presentation) : Type := p.completionLocObj.obj

/-- The canonical map on global coefficients. -/
def sectionMap (p : P.Presentation) : A →+* sections p :=
  (eqToHom (CompleteSeparatedTopCommRingCat.of_obj A).symm ≫ p.toCompletionLocObjHom.hom).val

theorem sectionMap_continuous (p : P.Presentation) : Continuous (sectionMap p) :=
  (eqToHom (CompleteSeparatedTopCommRingCat.of_obj A).symm ≫ p.toCompletionLocObjHom.hom).property

variable [IsTateRing A]

/-- Lift to the actual completed localization. The plus ring on the target
need not be the entire power-bounded subring. -/
theorem lift (p : P.Presentation) (v : spa (powerBoundedSubring A))
    (hv : v ∈ domain (powerBoundedSubring A) p) :
    ∃ w : Spv (sections p), w.IsContinuous ∧ comap (sectionMap p) w = v.val := by
  let S := Localization.Away p.den
  let h := p.hasDenominatorPower
  let := P.locUniformSpace p.num p.den S h
  have := P.isUniformAddGroup_locUniformSpace p.num p.den S h
  have := P.isTopologicalRing_locUniformSpace p.num p.den S h
  let V : (Subtype.val ⁻¹' rationalSubset (powerBoundedSubring A) p.num p.den :
      Set (spa (powerBoundedSubring A))) := ⟨v,hv⟩
  let y := (spaCompletedLocalizationHomeomorph P _ P.le_powerBoundedSubring p.num p.den S h).symm V
  have hy : comap (P.toCompletionLoc p.num p.den S h) y.val = v.val := by
    have h' := congrArg Subtype.val (spaComapLoc_spaCompletedLocalizationHomeomorph_symm P _
      P.le_powerBoundedSubring p.num p.den S h V)
    rw [spaComapLoc_val] at h'
    exact h'
  let t := eqToHom (completionLocObj_obj P p.num p.den S h)
  refine ⟨comap t.val y.val,IsContinuous.comap t.property ((mem_spa_iff _ _).mp y.property).1,?_⟩
  rw [ValuationSpectrum.comap_comap,← hy]
  have ht : eqToHom (CompleteSeparatedTopCommRingCat.of_obj A).symm ≫
      p.toCompletionLocObjHom.hom ≫ t =
      (⟨P.toCompletionLoc p.num p.den S h, P.continuous_toCompletionLoc p.num p.den S h⟩ :
        TopCommRingCat.of A ⟶ TopCommRingCat.of (Completion S)) := by
    unfold t
    rw [Presentation.toCompletionLocObjHom_hom]
    simp only [Category.assoc,eqToHom_trans_assoc,eqToHom_trans,eqToHom_refl,Category.id_comp,
      Category.comp_id]
    rfl
  exact congrArg (fun f ↦ comap f.val y.val) ht

end ScottishTwenty.Shell.Regions
end
