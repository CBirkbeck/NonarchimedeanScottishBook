module

public import LocalPerfectoid.Questions.Q39.Clearing
public import LocalPerfectoid.Questions.Q39.StalkLimit
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.CategoryTheory.Abelian.Exact

/-! # Integral sheaf quotients at a center

The cokernel of multiplication by a power of the pseudouniformizer is
taken in abelian sheaves. Its stalk is the filtered colimit of the local
rings at algebraic centers modulo the same power, as abelian groups.
-/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts.Integral
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
  TauCeti.Huber TauCeti.ValuationSpectrum

section Quotient

universe v
variable {S : Type v} [CommRing S] {A : AddCommGrpCat.{v}}
  (e : A ≅ AddCommGrpCat.of S) (f : A ⟶ A) (p : S)
  (he : ∀ a : A, e.hom (f a) = p * e.hom a)

def toQuotient : A →+ S ⧸ Ideal.span {p} :=
  (Ideal.Quotient.mk _).toAddMonoidHom.comp e.hom.hom

theorem toQuotient_surjective : Function.Surjective (toQuotient e p) := by
  intro z
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨a, rfl⟩ := (ConcreteCategory.bijective_of_isIso e.hom).2 u
  exact ⟨a, rfl⟩

include he in
theorem range_eq_kernel : f.hom.range = (toQuotient e p).ker := by
  ext a
  change (∃ b, f b = a) ↔ Ideal.Quotient.mk (Ideal.span {p}) (e.hom a) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨_, he b⟩
  rintro ⟨b, hb⟩
  obtain ⟨c, rfl⟩ := (ConcreteCategory.bijective_of_isIso e.hom).2 b
  exact ⟨c, (ConcreteCategory.bijective_of_isIso e.hom).1 ((he c).trans hb.symm)⟩

def cokernelIso : cokernel f ≅ AddCommGrpCat.of (S ⧸ Ideal.span {p}) :=
  AddCommGrpCat.cokernelIsoQuotient f ≪≫
    AddEquiv.toAddCommGrpIso
    ((QuotientAddGroup.quotientAddEquivOfEq (range_eq_kernel e f p he)).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective (toQuotient e p) (toQuotient_surjective e p)))

theorem cokernelIso_apply (a : A) :
    (cokernelIso e f p he).hom (cokernel.π f a) =
      Ideal.Quotient.mk (Ideal.span {p}) (e.hom a) := by
  have h : (AddCommGrpCat.cokernelIsoQuotient f).hom (cokernel.π f a) =
      QuotientAddGroup.mk' f.hom.range a := cokernel.π_desc_apply f _ _ a
  rw [cokernelIso, Iso.trans_hom, ConcreteCategory.comp_apply, h]
  rfl

end Quotient

universe u
variable {B : Type u} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
  [IsTopologicalRing B] [CompleteSpace B] [T0Space B]
  {P : PairOfDefinition B} {R : Subring B}
  (hR : ∀ ⦃a⦄, a ∈ R → IsPowerBounded a) (hP : P.ringOfDefinition ≤ R)
  (hs : (sections P R).IsSheaf) (x : spa R)

/-- Multiplication by a scalar which is invertible in the analytic ring
is injective on the integral sheaf. -/
theorem mult_mono {a : R} (ha : IsUnit (a : B)) : Mono (mult hR hP hs a) := by
  apply (sheafToPresheaf _ AddCommGrpCat).mono_of_mono_map
  change Mono (mult hR hP hs a).hom
  have h : ∀ U, Mono ((mult hR hP hs a).hom.app U) := by
    rintro ⟨U⟩
    rw [AddCommGrpCat.mono_iff_injective]
    intro y z he
    change Plus hR hP U at y z
    have hu : IsUnit (scalar P U a) :=
      (ha.map (Global.globalMap P R).hom).map
        ((sections P R).map (homOfLE (le_top : U ≤ ⊤)).op).hom
    apply incl_inj hR hP U
    apply hu.mul_right_inj.mp
    rw [← mult_apply hR hP hs, ← mult_apply hR hP hs, he]
  exact NatTrans.mono_of_mono_app _

/-- The multiplication sequence used in the passage to integral cohomology. -/
theorem mult_shortExact {a : R} (ha : IsUnit (a : B)) :
    (ShortComplex.mk _ _ (cokernel.condition (mult hR hP hs a))).ShortExact := by
  have := mult_mono hR hP hs ha
  exact { exact := ShortComplex.exact_cokernel _ }

abbrev forgetAdd : CommRingCat.{u} ⥤ AddCommGrpCat.{u} :=
  forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat

abbrev stalkAt (x : spa R) :=
  TopCat.Sheaf.forget AddCommGrpCat.{u} (TopCat.of ↥(spa R)) ⋙
    TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (X := TopCat.of ↥(spa R)) x

abbrev plusSections : TopCat.Presheaf AddCommGrpCat (TopCat.of ↥(spa R)) :=
  (plusSheaf hR hP hs).obj

def additiveStalk : (stalkAt x).obj (plusSheaf hR hP hs) ≅
    AddCommGrpCat.of (Center.PlusStalk hR hP x) :=
  (preservesColimitIso forgetAdd ((OpenNhds.inclusion (X := TopCat.of ↥(spa R)) x).op ⋙
    presentationLimitPlusPresheaf hR hP)).symm

omit [IsUniformAddGroup B] [CompleteSpace B] [T0Space B] in
theorem additiveStalk_germ (U : Opens ↥(spa R)) (hx : x ∈ U) (z : Plus hR hP U) :
    (additiveStalk hR hP hs x).hom ((plusSections hR hP hs).germ U x hx z) =
      (presentationLimitPlusPresheaf hR hP).germ U x hx z := by
  exact ConcreteCategory.congr_hom
    (ι_preservesColimitIso_inv forgetAdd ((OpenNhds.inclusion (X := TopCat.of ↥(spa R)) x).op ⋙
      presentationLimitPlusPresheaf hR hP) (op ⟨U, hx⟩)) z

include hR in
theorem germ_scalar (P : PairOfDefinition B) (U : Opens ↥(spa R)) (hx : x ∈ U) (b : B) :
    (sections P R).germ U x hx (scalar P U b) = Center.base hR x P b := by
  let p := PairOfDefinition.Presentation.trivial P
  have hp : IsOpen (Ideal.span (p.num : Set B) : Set B) := by simp [p]
  have hx' : x ∈ spaBasicOpen R p.num p.den := by simp [p]
  let _ := P.locUniformSpace p.num p.den _ p.hasDenominatorPower
  have _ := P.isUniformAddGroup_locUniformSpace p.num p.den _ p.hasDenominatorPower
  have _ := P.isTopologicalRing_locUniformSpace p.num p.den _ p.hasDenominatorPower
  have e := DFunLike.congr_fun (Center.germ_base hR x p hp hx') b
  rw [RingHom.comp_apply, Center.germ, presentationLimitRationalGerm_def, ← Category.assoc] at e
  change (sections P R).germ _ x hx' ((p.completionLocObjCommRingCatIso.inv ≫
    (presentationLimitRationalIsoInCommRingCat hR p hp).inv)
      (P.toCompletionLoc p.num p.den _ p.hasDenominatorPower b)) = _ at e
  rw [scalar_rational hR p hp] at e
  rw [scalar, TopCat.Presheaf.germ_res_apply] at e ⊢
  exact e

variable {π : R} (hπ : IsPseudoUniformizer (π : B))

theorem plusGerm_scalar (U : Opens ↥(spa R)) (hx : x ∈ U) (a : R) :
    (presentationLimitPlusPresheaf hR hP).germ U x hx
      (intoPlus hR hP U _ (scalar_mem hR hP U a)) = Center.plusBase hR hP x hπ a := by
  apply Center.ambient_injective hR hP x
  have h := TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx
    (presentationLimitPlusPresheafι hR hP) (intoPlus hR hP U _ (scalar_mem hR hP U a))
  rw [Center.ambient_plusBase]
  refine h.trans ?_
  change (sections P R).germ U x hx (incl hR hP U _) = _
  rw [incl_intoPlus, germ_scalar hR]

theorem additiveStalk_mult (a : R) (z : (stalkAt x).obj (plusSheaf hR hP hs)) :
    (additiveStalk hR hP hs x).hom ((stalkAt x).map (mult hR hP hs a) z) =
      Center.plusBase hR hP x hπ a * (additiveStalk hR hP hs x).hom z := by
  obtain ⟨U, hx, y, rfl⟩ := (plusSections hR hP hs).exists_germ_eq z
  have h := TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx (mult hR hP hs a).hom y
  change (stalkAt x).map (mult hR hP hs a) _ = _ at h
  rw [h]
  change Plus hR hP U at y
  change (additiveStalk hR hP hs x).hom ((plusSections hR hP hs).germ U x hx
    (intoPlus hR hP U _ (scalar_mem hR hP U a) * y)) = _
  rw [additiveStalk_germ, additiveStalk_germ, map_mul, plusGerm_scalar hR hP x hπ]

/-- The quotient in abelian sheaves, with no presheaf quotient assumption. -/
abbrev quotientSheaf (π : R) (n : ℕ) := cokernel (mult hR hP hs (π ^ n))

theorem additiveStalk_mult_pow (n : ℕ) (z : (stalkAt x).obj (plusSheaf hR hP hs)) :
    (additiveStalk hR hP hs x).hom ((stalkAt x).map (mult hR hP hs (π ^ n)) z) =
      Center.plusBase hR hP x hπ π ^ n * (additiveStalk hR hP hs x).hom z := by
  rw [← map_pow]
  exact additiveStalk_mult hR hP hs x hπ _ z

section Sheaf

variable {Y : TopCat.{u}} (y : Y)
  {F G : TopCat.Sheaf AddCommGrpCat.{u} Y} (f : F ⟶ G)

abbrev atPoint :=
  TopCat.Sheaf.forget AddCommGrpCat.{u} Y ⋙ TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} y

def stalkCokernel : (atPoint y).obj (cokernel f) ≅ cokernel ((atPoint y).map f) :=
  PreservesCokernel.iso (atPoint y) f

theorem stalkCokernel_apply (a : (atPoint y).obj G) :
    (stalkCokernel y f).hom ((atPoint y).map (cokernel.π f) a) =
      cokernel.π ((atPoint y).map f) a :=
  ConcreteCategory.congr_hom (PreservesCokernel.π_iso_hom (atPoint y) f) a

end Sheaf

/-- The stalk of the sheaf quotient is the quotient of the integral stalk. -/
def quotientStalkIso (n : ℕ) : (stalkAt x).obj (quotientSheaf hR hP hs π n) ≅
    AddCommGrpCat.of (Center.Stage.Target hR hP x hπ n) :=
  stalkCokernel (Y := TopCat.of ↥(spa R)) x (mult hR hP hs (π ^ n)) ≪≫
    cokernelIso (additiveStalk hR hP hs x) ((stalkAt x).map (mult hR hP hs (π ^ n)))
      (Center.plusBase hR hP x hπ π ^ n) (additiveStalk_mult_pow hR hP hs x hπ n)

theorem quotientStalkIso_apply (n : ℕ) (z : (stalkAt x).obj (plusSheaf hR hP hs)) :
    (quotientStalkIso hR hP hs x hπ n).hom
      ((stalkAt x).map (cokernel.π (mult hR hP hs (π ^ n))) z) =
    Ideal.Quotient.mk (Ideal.span {Center.plusBase hR hP x hπ π ^ n})
      ((additiveStalk hR hP hs x).hom z) := by
  erw [quotientStalkIso, Iso.trans_hom, ConcreteCategory.comp_apply, stalkCokernel_apply,
    cokernelIso_apply]

theorem quotientStalkIso_germ (n : ℕ) (U : Opens ↥(spa R)) (hx : x ∈ U) (z : Plus hR hP U) :
    (quotientStalkIso hR hP hs x hπ n).hom
      ((stalkAt x).map (cokernel.π (mult hR hP hs (π ^ n)))
        ((plusSections hR hP hs).germ U x hx z)) =
    Ideal.Quotient.mk (Ideal.span {Center.plusBase hR hP x hπ π ^ n})
      ((presentationLimitPlusPresheaf hR hP).germ U x hx z) := by
  exact (quotientStalkIso_apply hR hP hs x hπ n _).trans
    (congrArg (Ideal.Quotient.mk _) (additiveStalk_germ hR hP hs x U hx z))

/-- The center cocone takes values in the stalk of the sheaf quotient. -/
def quotientCocone (n : ℕ) :
    Cocone (Center.Stage.diagram π x n ⋙ forgetAdd) :=
  (forgetAdd.mapCocone (Center.Stage.cocone hR hP x hπ n)).extend
    (quotientStalkIso hR hP hs x hπ n).inv

/-- The filtered colimit of local rings at centers modulo πⁿ, as
abelian groups, computes the stalk of the actual sheaf quotient. -/
def quotientIsColimit (ho : IsOpen (R : Set B)) (n : ℕ) :
    IsColimit (quotientCocone hR hP hs x hπ n) :=
  @IsColimit.extendIso _ _ _ _ _ (forgetAdd.mapCocone (Center.Stage.cocone hR hP x hπ n))
    _ (quotientStalkIso hR hP hs x hπ n).inv (quotientStalkIso hR hP hs x hπ n).isIso_inv
    (Center.Stage.stalkAddIsColimit hR hP x hπ ho n)

def quotientColimitIso (ho : IsOpen (R : Set B)) (n : ℕ) :
    colimit (Center.Stage.diagram π x n ⋙ forgetAdd) ≅
      (stalkAt x).obj (quotientSheaf hR hP hs π n) :=
  (colimit.isColimit _).coconePointUniqueUpToIso (quotientIsColimit hR hP hs x hπ ho n)

end ScottishThirtyNine.Charts.Integral
end
