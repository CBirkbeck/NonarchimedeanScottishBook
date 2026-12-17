module
public import LocalPerfectoid.Questions.Q33.Retract
public import LocalPerfectoid.Questions.Q21.Sections

/-! # Coordinates on a rational open -/

@[expose] public section
noncomputable section
namespace ScottishThirtyThree
open TauCeti TauCeti.Huber TauCeti.Huber.PairOfDefinition TauCeti.ValuationSpectrum
open CategoryTheory Topology TopologicalSpace UniformSpace

variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [CompleteSpace A] [T0Space A]
    (P : PairOfDefinition A) {Ap : Subring A}

def base (U : Opens (spa Ap)) : A →+* Sections P U :=
  (eqToHom (CompleteSeparatedTopCommRingCat.of_obj A).symm ≫
    (toPresentationLimit (P := P) Ap U).hom).val

theorem res_base {U V : Opens (spa Ap)} (h : U ≤ V) (b : A) :
    res P h (base P V b) = base P U b := by
  have eq := congrArg (fun f ↦ eqToHom (CompleteSeparatedTopCommRingCat.of_obj A).symm ≫ f.hom)
    (toPresentationLimit_comp_presentationLimitMap (P := P) Ap h)
  exact congrArg (fun f ↦ f.val b) eq

variable [IsHuberRing A]

theorem coords (ha : IsRingOfIntegralElements Ap) (T : Finset A) (s : A)
    (hT : IsOpen (Ideal.span (T : Set A) : Set A)) :
    let U := spaBasicOpen Ap T s
    let S := Localization.Away s
    let d := P.hasDenominatorPower_of_isOpen_span T s S hT
    letI := P.locUniformSpace T s S d
    letI := P.isUniformAddGroup_locUniformSpace T s S d
    letI := P.isTopologicalRing_locUniformSpace T s S d
    ∃ (v : Sections P U →+* Completion S) (w : Completion S →+* Sections P U),
      Continuous v ∧ Continuous w ∧ Function.LeftInverse w v ∧ Function.LeftInverse v w ∧
      ∀ a, v (base P U a) = (algebraMap A S a : Completion S) := by
  let U := spaBasicOpen Ap T s
  let S := Localization.Away s
  let d := P.hasDenominatorPower_of_isOpen_span T s S hT
  let p : P.Presentation := ⟨T, s, d⟩
  let := P.locUniformSpace T s S d
  have := P.isUniformAddGroup_locUniformSpace T s S d
  have := P.isTopologicalRing_locUniformSpace T s S d
  let e := presentationLimitRationalIso Ap
    ha.isPowerBounded_of_mem p hT
  let l := completionLocObj_obj P T s S d
  let f := (TopCommRingCat.isCompleteSeparated.ι.mapIso e) ≪≫ eqToIso l
  let v : (presentationLimit (P := P) Ap U).obj ⟶ TopCommRingCat.of (Completion S) :=
    e.hom.hom ≫ eqToHom l
  refine ⟨v.val, f.inv.val, v.property, f.inv.property, ?_, ?_, ?_⟩
  · exact fun a ↦ ConcreteCategory.congr_hom f.hom_inv_id a
  · exact fun a ↦ ConcreteCategory.congr_hom f.inv_hom_id a
  have hk : toPresentationLimit (P := P) Ap U ≫ e.hom = p.toCompletionLocObjHom := by
    unfold e
    rw [presentationLimitRationalIso_hom, toPresentationLimit_comp_πToPresentation]
  have hv : eqToHom (CompleteSeparatedTopCommRingCat.of_obj A).symm ≫
      (toPresentationLimit (P := P) Ap U).hom ≫ v =
      (⟨P.toCompletionLoc T s S d, P.continuous_toCompletionLoc T s S d⟩ :
        TopCommRingCat.of A ⟶ TopCommRingCat.of (Completion S)) := by
    unfold v
    rw [← Category.assoc (toPresentationLimit _ _).hom e.hom.hom,
      ← ObjectProperty.FullSubcategory.comp_hom, hk, Presentation.toCompletionLocObjHom_hom]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp,
      Category.comp_id]
    rfl
  have hf (a : A) : v.val (base P U a) = P.toCompletionLoc T s S d a :=
    congrArg (fun f ↦ f.val a) hv
  intro a
  rw [← P.toCompletionLoc_apply T s S d a]
  exact hf a

theorem dense_fractions (ha : IsRingOfIntegralElements Ap) (T : Finset A) (s : A)
    (hT : IsOpen (Ideal.span (T : Set A) : Set A)) :
    let U := spaBasicOpen Ap T s
    IsUnit (base P U s) ∧
    Dense {x : Sections P U | ∃ n : ℕ, ∃ a, x * base P U s ^ n = base P U a} := by
  let S := Localization.Away s
  let d := P.hasDenominatorPower_of_isOpen_span T s S hT
  let := P.locUniformSpace T s S d
  have := P.isUniformAddGroup_locUniformSpace T s S d
  have := P.isTopologicalRing_locUniformSpace T s S d
  obtain ⟨v, w, _, hw, h, _, hv⟩ := coords P ha T s hT
  apply ScottishTwentyOne.Tilde.fractions_completion (S := S) w hw h.surjective
  exact fun a ↦ by rw [← hv, h]

end ScottishThirtyThree
end
