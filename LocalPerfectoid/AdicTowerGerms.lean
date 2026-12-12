module

public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Affinoid.Comap

/-!
# A lower bound on all sections of a neighbourhood

If a self-map takes the whole adic spectrum into a rational open, evaluation
at the induced point of any section on the open can be compared to
evaluation of a global coefficient at the original point. This argument
uses the rational restriction rings directly and does not assume sheafiness.
-/

@[expose] public section

namespace LocalPerfectoid.ScottishBook.Tower
noncomputable section

open TauCeti TauCeti.Huber TauCeti.Huber.PairOfDefinition TauCeti.ValuationSpectrum
open CategoryTheory TopologicalSpace Opposite

variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [CompleteSpace A] [T0Space A]
    {P : PairOfDefinition A} {Ap : Subring A}
    (hA : ∀ ⦃a : A⦄, a ∈ Ap → IsPowerBounded a) (hP : P.ringOfDefinition ≤ Ap)

abbrev ChartRing (q : P.Presentation) : CommRingCat :=
  (TopCommRingCat.isCompleteSeparated.ι ⋙ forget₂ TopCommRingCat CommRingCat).obj q.completionLocObj

abbrev coeff (q : P.Presentation) : A →+* ChartRing q := q.toCompletionLocTopHom.val

omit [IsUniformAddGroup A] [CompleteSpace A] [T0Space A] in
theorem coeff_point (q : P.Presentation) (x : spa Ap) (hx : x ∈ spaBasicOpen Ap q.num q.den) :
    comap (coeff q) (rationalLocalizationPoint hP q x hx) = x := by
  rw [coeff,Presentation.toCompletionLocTopHom_eq]
  exact comap_rationalLocalizationPoint hP q x hx

include hA in
theorem trivial_surj : Function.Surjective (coeff (Presentation.trivial P)) := by
  let q := Presentation.trivial P
  have hr : spaBasicOpen Ap q.num q.den = ⊤ := by simp [q]
  have hh : IsOpen (Ideal.span (q.num : Set A) : Set A) := by simp [q]
  have he : IsIso q.toCompletionLocObjHom := by
    have hcomp := toCompletionLocObjHom_comp_presentationLimitRationalIso_inv Ap hA q hh
    have hz : IsIso (toPresentationLimit (P := P) Ap (spaBasicOpen Ap q.num q.den)) := by
      rw [hr]
      exact isIso_toPresentationLimit_top Ap hA
    rw [← hcomp] at hz
    exact IsIso.of_isIso_comp_right q.toCompletionLocObjHom (presentationLimitRationalIso Ap hA q hh).inv
  have ht : IsIso q.toCompletionLocTopHom := by
    have he' := (TopCommRingCat.isCompleteSeparated.ι).map_isIso q.toCompletionLocObjHom
    change IsIso q.toCompletionLocObjHom.hom at he'
    rw [Presentation.toCompletionLocObjHom_hom] at he'
    rw [Presentation.toCompletionLocTopHom_eq]
    exact IsIso.of_isIso_comp_left (eqToHom (CompleteSeparatedTopCommRingCat.of_obj A)) _
  intro a
  exact ⟨(asIso q.toCompletionLocTopHom).inv a, (asIso q.toCompletionLocTopHom).inv_hom_id_apply a⟩

def LowerBound {R : Type} [CommRing R] (v : Spv R) (a b c : R) : Prop :=
  ∀ z, v.toValuativeRel.vle c (a * z - b)

theorem lower_comap {R S : Type} [CommRing R] [CommRing S]
    (j : R →+* S) (v : Spv S) (a b c : R) (h : LowerBound v (j a) (j b) (j c)) :
    LowerBound (comap j v) a b c := by
  intro z
  rw [comap_vle,map_sub,map_mul]
  exact h (j z)

omit [IsUniformAddGroup A] [CompleteSpace A] [T0Space A] in
theorem lower_trivial (x : spa Ap)
    (hx : x ∈ spaBasicOpen Ap (Presentation.trivial P).num (Presentation.trivial P).den)
    (a b c : A) (h : LowerBound x.val a b c)
    (hs : Function.Surjective (coeff (Presentation.trivial P))) :
    let q := Presentation.trivial P
    LowerBound (rationalLocalizationPoint hP q x hx) (coeff q a) (coeff q b) (coeff q c) := by
  let q := Presentation.trivial P
  intro q z
  obtain ⟨t,rfl⟩ := hs z
  have he := h t
  rw [← coeff_point hP q x hx,comap_vle,map_sub,map_mul] at he
  exact he

include hA in
theorem lower_chart (φ : A →+* A) (hc : Continuous φ)
    (hp : ∀ a ∈ Ap, φ a ∈ Ap) (q : P.Presentation)
    (hsub : ∀ x, spaComap φ hc Ap Ap hp x ∈ spaBasicOpen Ap q.num q.den)
    (x : spa Ap) (a b c : A) (h : LowerBound x.val (φ a) (φ b) (φ c)) :
    LowerBound (rationalLocalizationPoint hP q (spaComap φ hc Ap Ap hp x) (hsub x))
      (coeff q a) (coeff q b) (coeff q c) := by
  let t := Presentation.trivial P
  have hs : rationalSubset Ap t.num t.den ⊆
      comap φ ⁻¹' rationalSubset Ap q.num q.den := by
    intro v hv
    have hv' := mem_spaBasicOpen.mp (hsub ⟨v,rationalSubset_subset_spa _ _ _ hv⟩)
    rw [spaComap_val] at hv'
    exact hv'
  let d := Presentation.mapHomOfSubset φ hc Ap Ap hA q t hs
  have hd : q.toCompletionLocTopHom ≫ d.hom =
      (⟨φ, hc⟩ : TopCommRingCat.of A ⟶ TopCommRingCat.of A) ≫ t.toCompletionLocTopHom :=
    Presentation.toCompletionLocTopHom_comp_mapHomOfSubset _ _ _ _ _ _ _ _
  have hx : x ∈ spaBasicOpen Ap t.num t.den := by simp [t]
  have he := comap_map_rationalLocalizationPoint φ hc hp hP hP d hd x hx (hsub x)
  rw [← he]
  apply lower_comap
  let f := ((TopCommRingCat.isCompleteSeparated.ι ⋙ forget₂ TopCommRingCat CommRingCat).map d).hom
  have he' (e : A) : f (coeff q e) = coeff t (φ e) := DFunLike.congr_fun (congrArg Subtype.val hd) e
  rw [he',he',he']
  exact lower_trivial hP x hx _ _ _ h (trivial_surj (Ap := Ap) hA)


theorem germ_coeff (q : P.Presentation) (hq : IsOpen (Ideal.span (q.num : Set A) : Set A))
    (x : spa Ap) (hx : x ∈ spaBasicOpen Ap q.num q.den) :
    (presentationLimitRationalGerm hA q hq x hx).hom.comp (coeff q) =
      presentationLimitGlobalGerm P Ap x := by
  let L := TopCommRingCat.isCompleteSeparated.ι ⋙ forget₂ TopCommRingCat CommRingCat
  let U := spaBasicOpen Ap q.num q.den
  let i : U ⟶ ⊤ := homOfLE le_top
  let F := presentationLimitPresheafInCommRingCat P Ap
  let c := (forget₂ TopCommRingCat CommRingCat).map
    (eqToHom (CompleteSeparatedTopCommRingCat.of_obj A).symm)
  have hc : coeff q = (c ≫ L.map q.toCompletionLocObjHom).hom := by
    change q.toCompletionLocTopHom.val =
      ((eqToHom (CompleteSeparatedTopCommRingCat.of_obj A).symm) ≫ q.toCompletionLocObjHom.hom).val
    rw [Presentation.toCompletionLocObjHom_hom, Presentation.toCompletionLocTopHom_eq,
      eqToHom_trans_assoc,eqToHom_refl,Category.id_comp]
  rw [hc, presentationLimitGlobalGerm_def]
  change ((c ≫ L.map q.toCompletionLocObjHom) ≫ presentationLimitRationalGerm hA q hq x hx).hom =
    (c ≫ L.map (toPresentationLimit Ap ⊤) ≫ _ ≫ F.germ ⊤ x _).hom
  apply congrArg CommRingCat.Hom.hom
  rw [presentationLimitRationalGerm_def,presentationLimitRationalIsoInCommRingCat_inv,
    Category.assoc,Category.assoc ((TopCommRingCat.isCompleteSeparated.ι ⋙ forget₂ TopCommRingCat CommRingCat).map _),← Category.assoc (L.map q.toCompletionLocObjHom),← Functor.map_comp,
    toCompletionLocObjHom_comp_presentationLimitRationalIso_inv,
    ← toPresentationLimit_comp_presentationLimitMap Ap (le_top : U ≤ ⊤),Functor.map_comp,
    Category.assoc]
  have hmap := presentationLimitPresheafInCommRingCat_map P Ap i.op
  have hm : L.map (presentationLimitMap (P := P) (Aplus := Ap) (le_top : U ≤ ⊤)) ≫
        eqToHom (presentationLimitPresheafInCommRingCat_obj P Ap (op U)).symm =
      eqToHom (presentationLimitPresheafInCommRingCat_obj P Ap (op ⊤)).symm ≫ F.map i.op := by
    rw [← cancel_epi (eqToHom (presentationLimitPresheafInCommRingCat_obj P Ap (op ⊤))),
      eqToHom_trans_assoc,eqToHom_refl,Category.id_comp,
      ← Category.assoc,← hmap,Category.assoc,eqToHom_trans,eqToHom_refl,Category.comp_id]
  rw [← Category.assoc (L.map (presentationLimitMap _)),hm,Category.assoc,
    F.germ_res i x hx]


/-- The coefficient bounds hold for the germ of every section over any
open containing the chosen rational domain. -/
theorem lower_germ (q : P.Presentation) (hq : IsOpen (Ideal.span (q.num : Set A) : Set A))
    (x : spa Ap) (hx : x ∈ spaBasicOpen Ap q.num q.den)
    (a b c : A)
    (h : LowerBound (rationalLocalizationPoint hP q x hx) (coeff q a) (coeff q b) (coeff q c))
    (V : Opens ↥(spa Ap)) (hv : spaBasicOpen Ap q.num q.den ≤ V)
    (s : (presentationLimitPresheafInCommRingCat P Ap).obj (op V)) :
    let η := presentationLimitGlobalGerm P Ap x
    (presentationLimitStalkValuation hA hP x).toValuativeRel.vle (η c)
      (η a * ((presentationLimitPresheafInCommRingCat P Ap).germ V x (hv hx)) s - η b) := by
  let i := homOfLE hv
  let F := presentationLimitPresheafInCommRingCat P Ap
  let R := presentationLimitRationalIsoInCommRingCat hA q hq
  let z := R.hom (F.map i.op s)
  have hz : (presentationLimitRationalGerm hA q hq x hx).hom z = F.germ V x (hv hx) s := by
    rw [presentationLimitRationalGerm_def]
    change F.germ _ x hx (R.inv (R.hom _)) = _
    rw [R.hom_inv_id_apply,F.germ_res_apply i]
  have hb := h z
  rw [← comap_presentationLimitRationalGerm_presentationLimitStalkValuation hA hP q hq x hx,
    comap_vle,map_sub,map_mul,hz] at hb
  dsimp only
  rw [← germ_coeff hA q hq x hx]
  exact hb

end
end LocalPerfectoid.ScottishBook.Tower
