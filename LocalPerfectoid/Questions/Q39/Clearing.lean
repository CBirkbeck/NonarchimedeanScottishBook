module

public import LocalPerfectoid.Questions.Q39.GlobalSections
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.Plus.Sheaf
public import Mathlib.Topology.Sheaves.AddCommGrpCat

/-! # Clearing denominators of integral sections on binary covers -/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts.Integral
open TauCeti TauCeti.Huber TauCeti.Huber.PairOfDefinition TauCeti.ValuationSpectrum
  CategoryTheory TopologicalSpace UniformSpace Opposite Filter Topology

variable {B : Type*} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
  [IsTopologicalRing B] [CompleteSpace B] [T0Space B]
  {P : PairOfDefinition B} {R : Subring B}
  (hR : ∀ ⦃a⦄, a ∈ R → IsPowerBounded a) (hP : P.ringOfDefinition ≤ R)

abbrev sections (P : PairOfDefinition B) (R : Subring B) :=
  presentationLimitPresheafInCommRingCat P R

def scalar (P : PairOfDefinition B) (U : Opens ↥(spa R)) (b : B) :=
  (sections P R).map (homOfLE (le_top : U ≤ ⊤)).op (Global.globalMap P R b)

theorem res_scalar {U V : Opens ↥(spa R)} (i : V ⟶ U) (b : B) :
    (sections P R).map i.op (scalar P U b) = scalar P V b := by
  rw [scalar, ← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

theorem scalar_mem (U : Opens ↥(spa R)) (π : R) :
    scalar P U π ∈ presentationLimitPlusSubring hR hP U := by
  apply presentationLimitPlusSubring_le_comap hR hP (homOfLE (le_top : U ≤ ⊤)).op
  apply (Global.plus_iff P R hR hP π).mpr
  exact fun x ↦ ((mem_spa_iff ..).mp x.property).2 π π.property

theorem scalar_rational (p : P.Presentation)
    (hp : IsOpen (Ideal.span (p.num : Set B) : Set B)) (b : B) :
    letI := P.locUniformSpace p.num p.den _ p.hasDenominatorPower
    letI := P.isUniformAddGroup_locUniformSpace p.num p.den _ p.hasDenominatorPower
    letI := P.isTopologicalRing_locUniformSpace p.num p.den _ p.hasDenominatorPower
    (p.completionLocObjCommRingCatIso.inv ≫ (presentationLimitRationalIsoInCommRingCat hR p hp).inv)
      (P.toCompletionLoc p.num p.den _ p.hasDenominatorPower b) =
      scalar P (spaBasicOpen R p.num p.den) b := by
  let _ := P.locUniformSpace p.num p.den _ p.hasDenominatorPower
  have _ := P.isUniformAddGroup_locUniformSpace p.num p.den _ p.hasDenominatorPower
  have _ := P.isTopologicalRing_locUniformSpace p.num p.den _ p.hasDenominatorPower
  let i := (homOfLE (le_top : spaBasicOpen R p.num p.den ≤ ⊤)).op
  suffices he : CommRingCat.ofHom (P.toCompletionLoc p.num p.den _ p.hasDenominatorPower) ≫
      p.completionLocObjCommRingCatIso.inv ≫
      (presentationLimitRationalIsoInCommRingCat hR p hp).inv =
      Global.globalMap P R ≫ (sections P R).map i by
    exact ConcreteCategory.congr_hom he b
  erw [← Category.assoc, Presentation.ofHom_toCompletionLoc_comp_completionLocObjCommRingCatIso_inv,
    presentationLimitRationalIsoInCommRingCat_inv, Category.assoc, ← Category.assoc _ _ (eqToHom _),
    ← Functor.map_comp, toCompletionLocObjHom_comp_presentationLimitRationalIso_inv]
  unfold Global.globalMap sections
  apply (cancel_mono (eqToHom (presentationLimitPresheafInCommRingCat_obj P R
    (op (spaBasicOpen R p.num p.den))))).mp
  erw [Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
    Category.assoc, Category.assoc, Category.assoc, presentationLimitPresheafInCommRingCat_map,
    ← Category.assoc (eqToHom _), eqToHom_trans, eqToHom_refl, Category.id_comp,
    ← Functor.map_comp (TopCommRingCat.isCompleteSeparated.ι ⋙ forget₂ TopCommRingCat CommRingCat)
      (toPresentationLimit (P := P) R ⊤), toPresentationLimit_comp_presentationLimitMap]

theorem clear (p : P.Presentation)
    (hp : IsOpen (Ideal.span (p.num : Set B) : Set B)) {π : R} (hπ : IsPseudoUniformizer (π : B))
    (z : (sections P R).obj (op (spaBasicOpen R p.num p.den))) :
    ∀ᶠ n : ℕ in atTop, scalar P (spaBasicOpen R p.num p.den) (π : B) ^ n * z ∈
      presentationLimitPlusSubring hR hP (spaBasicOpen R p.num p.den) := by
  let S := Localization.Away p.den
  let _ := P.locUniformSpace p.num p.den S p.hasDenominatorPower
  have _ := P.isUniformAddGroup_locUniformSpace p.num p.den S p.hasDenominatorPower
  have _ := P.isTopologicalRing_locUniformSpace p.num p.den S p.hasDenominatorPower
  let ρ := P.toCompletionLoc p.num p.den S p.hasDenominatorPower
  let V := P.completedPlusSubring R p.num p.den S p.hasDenominatorPower
  let e := p.completionLocObjCommRingCatIso.inv ≫
    (presentationLimitRationalIsoInCommRingCat hR p hp).inv
  obtain ⟨w, rfl⟩ := (ConcreteCategory.bijective_of_isIso e).2 z
  have hv : IsOpen (V : Set (Completion S)) := P.isOpen_completedPlusSubring R
    (fun j _ ↦ hP j.property) _ _ _ _
  have h : Tendsto (fun n : ℕ ↦ ρ (π : B) ^ n) atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ ↦ (π : B) ^ n) atTop (𝓝 0) := hπ.isTopologicallyNilpotent
    have hc : Continuous ρ := P.continuous_toCompletionLoc _ _ _ _
    simpa only [Function.comp_def, map_pow, map_zero] using (hc.tendsto 0).comp ht
  filter_upwards [(h.mul_const w).eventually (hv.mem_nhds (by rw [zero_mul]; exact V.zero_mem))]
    with n hn
  change ρ (π : B) ^ n * w ∈ P.completedPlusSubring R p.num p.den S p.hasDenominatorPower at hn
  rw [← comap_presentationLimitPlusSubring_spaBasicOpen hR hP p hp, Subring.mem_comap] at hn
  rw [map_mul, map_pow, scalar_rational] at hn
  exact hn

variable (hs : (sections P R).IsSheaf)

/-- The additive sheaf underlying the actual integral sections. -/
def plusSheaf (hs : (sections P R).IsSheaf) :
    Sheaf (Opens.grothendieckTopology ↥(spa R)) AddCommGrpCat :=
  ⟨presentationLimitPlusPresheaf hR hP ⋙
  (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat),
    CategoryTheory.Presheaf.isSheaf_comp_of_isSheaf _ _ _
      (isSheaf_presentationLimitPlusPresheaf_of_isSheaf hR hP hs)⟩

abbrev Plus (U : Opens ↥(spa R)) := (presentationLimitPlusPresheaf hR hP).obj (op U)

def incl (U : Opens ↥(spa R)) : Plus hR hP U →+* (sections P R).obj (op U) :=
  ((presentationLimitPlusPresheafι hR hP).app (op U)).hom

section
omit [IsUniformAddGroup B] [CompleteSpace B] [T0Space B]

theorem incl_inj (U : Opens ↥(spa R)) : Function.Injective (incl hR hP U) := by
  rw [incl, presentationLimitPlusPresheafι_app]
  intro a b hab
  apply (eqToIso (presentationLimitPlusPresheaf_obj hR hP
    (op U))).commRingCatIsoToRingEquiv.injective
  exact Subtype.ext hab

theorem incl_res {U V : Opens ↥(spa R)} (i : V ⟶ U) (z : Plus hR hP U) :
    incl hR hP V ((presentationLimitPlusPresheaf hR hP).map i.op z) =
      (sections P R).map i.op (incl hR hP U z) :=
  ConcreteCategory.congr_hom ((presentationLimitPlusPresheafι hR hP).naturality i.op) z

def intoPlus (U : Opens ↥(spa R)) (z : (sections P R).obj (op U))
    (hz : z ∈ presentationLimitPlusSubring hR hP U) : Plus hR hP U :=
  (eqToIso (presentationLimitPlusPresheaf_obj hR hP (op U))).inv ⟨z, hz⟩

theorem incl_intoPlus (U : Opens ↥(spa R)) (z : (sections P R).obj (op U))
    (hz : z ∈ presentationLimitPlusSubring hR hP U) :
    incl hR hP U (intoPlus hR hP U z hz) = z := by
  rw [incl, presentationLimitPlusPresheafι_app]
  exact congrArg (fun t : presentationLimitPlusSubring hR hP U ↦ t.val)
    ((eqToIso (presentationLimitPlusPresheaf_obj hR hP
      (op U))).commRingCatIsoToRingEquiv.apply_symm_apply ⟨z, hz⟩)

end

def mult (π : R) : plusSheaf hR hP hs ⟶ plusSheaf hR hP hs :=
  ⟨{ app := fun U ↦ AddCommGrpCat.ofHom (AddMonoidHom.mulLeft
        (intoPlus hR hP U.unop _ (scalar_mem hR hP _ π)))
     naturality := by
      rintro ⟨U⟩ ⟨V⟩ i
      apply AddCommGrpCat.hom_ext
      apply AddMonoidHom.ext
      intro z
      change Plus hR hP U at z
      change intoPlus hR hP V _ (scalar_mem hR hP V π) *
        (presentationLimitPlusPresheaf hR hP).map i z =
        (presentationLimitPlusPresheaf hR hP).map i (intoPlus hR hP U _ (scalar_mem hR hP U π) * z)
      apply incl_inj hR hP V
      rw [map_mul, map_mul, incl_intoPlus, map_mul]
      congr 1
      erw [incl_res hR hP i.unop, incl_intoPlus, res_scalar]
  }⟩

theorem mult_apply (π : R) (U : Opens ↥(spa R)) (z : Plus hR hP U) :
    incl hR hP U ((mult hR hP hs π).hom.app (op U) z) =
      scalar P U π * incl hR hP U z := by
  change incl hR hP U (intoPlus hR hP U _ (scalar_mem hR hP U π) * z) = _
  rw [map_mul, incl_intoPlus]

theorem mult_pow (π : R) (U : Opens ↥(spa R)) (n : ℕ) (z : Plus hR hP U) :
    incl hR hP U (((mult hR hP hs π).hom.app (op U))^[n] z) =
      scalar P U π ^ n * incl hR hP U z := by
  induction n with
  | zero => rw [pow_zero, one_mul]; rfl
  | succ n ih =>
    erw [Function.iterate_succ_apply', mult_apply, ih, pow_succ', mul_assoc]

theorem split {π : R} (hπ : IsPseudoUniformizer (π : B)) (p q : P.Presentation)
    (hp : IsOpen (Ideal.span (p.num : Set B) : Set B))
    (hq : IsOpen (Ideal.span (q.num : Set B) : Set B)) :
    let U := spaBasicOpen R p.num p.den
    let V := spaBasicOpen R q.num q.den
    let O := sections P R
    (∀ z : O.obj (op (U ⊓ V)), ∃ (x : O.obj (op U)) (y : O.obj (op V)),
      O.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op x -
        O.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op y = z) →
    ∀ z : Plus hR hP (U ⊓ V), ∃ (n : ℕ) (x : Plus hR hP U) (y : Plus hR hP V),
      ((mult hR hP hs π).hom.app (op (U ⊓ V)))^[n] z =
        (presentationLimitPlusPresheaf hR hP).map (homOfLE inf_le_left).op x -
          (presentationLimitPlusPresheaf hR hP).map (homOfLE inf_le_right).op y := by
  intro U V O h z
  obtain ⟨x, y, he⟩ := h (incl hR hP _ z)
  obtain ⟨n, hx, hy⟩ := ((clear hR hP p hp hπ x).and (clear hR hP q hq hπ y)).exists
  refine ⟨n, intoPlus hR hP U _ hx, intoPlus hR hP V _ hy, ?_⟩
  apply incl_inj hR hP (U ⊓ V)
  erw [mult_pow, map_sub, incl_res, incl_res, incl_intoPlus, incl_intoPlus,
    map_mul, map_mul, map_pow, map_pow, res_scalar, res_scalar, ← mul_sub, he]

end ScottishThirtyNine.Charts.Integral
end
