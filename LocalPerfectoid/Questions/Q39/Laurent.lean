/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LocalPerfectoid.Questions.Q09.LaurentTree
public import LocalPerfectoid.Questions.Q09.LaurentCover
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.Stalk.Basic

/-! # Difference of ordinary sections across a Laurent cut

The first comparison adapts the transport in Tau Ceti's
`Spa.StructurePresheaf.LaurentCover.Basic` to the unconditional difference
theorem of Question 9. The second uses the localization comparison, as in
`Spa.StructurePresheaf.LaurentCover.Restrict`, on the variable ratio of an
arbitrary node of the Laurent tree.
-/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Laurent
open CategoryTheory TopologicalSpace Topology TauCeti.Huber TauCeti.Huber.PairOfDefinition
open TauCeti.ValuationSpectrum ScottishNine.LaurentTree
open scoped Pointwise
attribute [local instance] Classical.decEq
universe v

-- An equality transport of topological rings is undone by the reverse transport. This is
-- `(eqToIso e).hom_inv_id_apply x` restated with `.1`, so that `rw` matches the `.1` terms here.
private theorem eqToHom_symm_apply_eqToHom_apply {X Y : TopCommRingCat.{v}} (e : X = Y) (x : X) :
    (eqToHom e.symm).val ((eqToHom e).val x) = x := (eqToIso e).hom_inv_id_apply x

section Rational

variable {A : Type} [CommRing A] [UniformSpace A] [IsTopologicalRing A]
  {P : PairOfDefinition A} {Aplus : Subring A} (hAplus : ∀ ⦃a⦄, a ∈ Aplus → IsPowerBounded a)

-- A set containing `1` spans the unit ideal, which is open.
omit [IsTopologicalRing A] in
private theorem isOpen_span_of_one_mem {s : Set A} (h : (1 : A) ∈ s) :
    IsOpen (Ideal.span s : Set A) := (Ideal.eq_top_iff_one _).2 (Ideal.subset_span h) ▸ isOpen_univ

-- The presentation `({f, 1}, 1)` (`true`) or `({1}, f)` (`false`) of a Laurent piece.
variable (P) in
private noncomputable abbrev laurentPresentation (f : A) (b : Bool) : Presentation P where
  num := cond b ({f, 1} : Finset A) ({1} : Finset A)
  den := cond b 1 f
  hasDenominatorPower := hasDenominatorPower_of_isOpen_span P _ _ _ <|
    isOpen_span_of_one_mem <| by cases b <;> simp

-- The presentation `({f², f, 1}, 1 · f)` of the overlap of the two Laurent pieces, spelled
-- `({f * f, f, 1}, 1 * f)` as in `laurentCover_exact` so that the two agree definitionally.
variable (P) in
private noncomputable abbrev laurentOverlapPresentation (f : A) : Presentation P where
  num := ({f * f, f, 1} : Finset A)
  den := 1 * f
  hasDenominatorPower := hasDenominatorPower_of_isOpen_span P _ _ _ <|
    isOpen_span_of_one_mem <| by simp

-- The numerator ideals of the Laurent pieces are open.
variable (P) in
private theorem isOpen_span_laurentPresentation (f : A) (b : Bool) :
    IsOpen (Ideal.span ((laurentPresentation P f b).num : Set A) : Set A) :=
  isOpen_span_of_one_mem <| by cases b <;> simp

-- Under `presentationLimitRationalIso`, restriction from `R(p)` to `R(q)` along a refinement with
-- cofactor `r` is `restrictionRingHom`.
private theorem rationalIso_map_apply (p q : Presentation P)
    (hp : IsOpen (Ideal.span (p.num : Set A) : Set A))
    (hq : IsOpen (Ideal.span (q.num : Set A) : Set A)) (r : A) (hr : q.den = p.den * r)
    (hT : ∀ t ∈ p.num, t * r ∈ q.num)
    (h : spaBasicOpen Aplus q.num q.den ≤ spaBasicOpen Aplus p.num p.den)
    (z : presentationLimit (P := P) Aplus (spaBasicOpen Aplus p.num p.den)) :
    (eqToHom (completionLocObj_obj P q.num q.den _ q.hasDenominatorPower)).val
        ((presentationLimitRationalIso Aplus hAplus q hq).hom.hom.val
          ((presentationLimitMap h).hom.val z)) =
      restrictionRingHom P p.num p.den _ p.hasDenominatorPower q.num q.den _ q.hasDenominatorPower r
        hr hT ((eqToHom (completionLocObj_obj P p.num p.den _ p.hasDenominatorPower)).val
          ((presentationLimitRationalIso Aplus hAplus p hp).hom.hom.val z)) := by
  have key := (Iso.inv_comp_eq _).1 <|
    (presentationLimitRationalIso_inv_comp_map_comp_hom Aplus hAplus p q hp hq h).trans <|
      (restrictionHom_eq_homOfRationalSubsetSubset Aplus hAplus
        (Presentation.le_def.mpr ⟨r, hr, hT⟩)).symm.trans (Presentation.restrictionHom_eq _ r hr hT)
  refine (congrArg (fun g ↦ (eqToHom (completionLocObj_obj ..)).val (g.hom.val z)) key).trans ?_
  rw [ObjectProperty.FullSubcategory.comp_hom, restrictionObjHom_eq_completionLocObjHom,
    completionLocObjHom_hom]
  exact eqToHom_symm_apply_eqToHom_apply _ _

theorem laurent_difference (P : PairOfDefinition A)
    (hAplus : ∀ ⦃a⦄, a ∈ Aplus → IsPowerBounded a) (f : A) :
    Function.Surjective fun (x :
        presentationLimit (P := P) Aplus (laurentCoverOpen Aplus f true) ×
          presentationLimit (P := P) Aplus (laurentCoverOpen Aplus f false)) ↦
      (presentationLimitMap (P := P) (inf_le_left :
        laurentCoverOpen Aplus f true ⊓ laurentCoverOpen Aplus f false ≤ _)).hom.val x.1 -
      (presentationLimitMap (P := P) (inf_le_right :
        laurentCoverOpen Aplus f true ⊓ laurentCoverOpen Aplus f false ≤ _)).hom.val x.2 := by
  classical
  let p := laurentPresentation P f
  let q := laurentOverlapPresentation P f
  have hp := isOpen_span_laurentPresentation P f
  have hq : IsOpen (Ideal.span (q.num : Set A) : Set A) :=
    isOpen_span_of_one_mem (by simp [q])
  have hT₁ : ∀ t ∈ (p true).num, t * f ∈ q.num := by grind
  have hT₂ : ∀ t ∈ (p false).num, t * 1 ∈ q.num := by grind
  -- The ring-level overlap presentation represents the intersection of the two Laurent opens.
  have hnum : ({f, 1} : Finset A) * ({f, 1} : Finset A) = ({f * f, f, 1} : Finset A) := by
    ext
    simp [Finset.mem_mul, eq_comm]
    tauto
  have hEq : spaBasicOpen Aplus q.num q.den =
      laurentCoverOpen Aplus f true ⊓ laurentCoverOpen Aplus f false := by
    ext x
    simp only [Opens.coe_inf, Set.mem_inter_iff, SetLike.mem_coe, mem_spaBasicOpen]
    rw [← Set.mem_inter_iff, rationalSubset_inter]
    simp [q, hnum]
  have hInv : Function.LeftInverse (presentationLimitMap (P := P) hEq.ge).hom.val
      (presentationLimitMap (P := P) hEq.le).hom.val := fun z ↦ by
    rw [presentationLimitMap_apply_presentationLimitMap_apply, presentationLimitMap_refl]
    exact ConcreteCategory.id_apply z
  -- Transport `laurent_surjective` through the rational-section isomorphisms.
  let _ := locUniformSpace P q.num q.den _ q.hasDenominatorPower
  have _ := isUniformAddGroup_locUniformSpace P q.num q.den _ q.hasDenominatorPower
  intro z
  obtain ⟨u, v, huv⟩ := ScottishNine.Laurent.laurent_surjective P f (Localization.Away (1 : A))
    (Localization.Away f) (Localization.Away (1 * f)) (p true).hasDenominatorPower
    (p false).hasDenominatorPower q.hasDenominatorPower
    ((eqToHom (completionLocObj_obj P q.num q.den _ q.hasDenominatorPower)).val
      ((presentationLimitRationalIso Aplus hAplus q hq).hom.hom.val
        ((presentationLimitMap hEq.le).hom.val z)))
  obtain ⟨x₁, rfl⟩ :=
    (bijective_presentationLimitRationalIso_hom Aplus hAplus (p true) (hp true)).2 u
  obtain ⟨x₂, rfl⟩ :=
    (bijective_presentationLimitRationalIso_hom Aplus hAplus (p false) (hp false)).2 v
  refine ⟨(x₁, x₂),
    (bijective_presentationLimitRationalIso_hom Aplus hAplus q hq).1.comp hInv.injective ?_⟩
  simp only [Function.comp_apply, map_sub, presentationLimitMap_apply_presentationLimitMap_apply,
    rationalIso_map_apply hAplus (p true) q (hp true) hq f rfl hT₁,
    rationalIso_map_apply hAplus (p false) q (hp false) hq 1 (mul_comm 1 f) hT₂]
  exact huv

end Rational

section Transport

variable {A : Type v} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  (P : PairOfDefinition A) {Aplus : Subring A}

def Difference (U V : Opens ↥(spa Aplus)) : Prop :=
  Function.Surjective fun x : presentationLimit (P := P) Aplus U ×
      presentationLimit (P := P) Aplus V ↦
    (presentationLimitMap (P := P) (inf_le_left : U ⊓ V ≤ U)).hom.val x.1 -
    (presentationLimitMap (P := P) (inf_le_right : U ⊓ V ≤ V)).hom.val x.2

theorem difference_of_localization (hAplus : ∀ ⦃a⦄, a ∈ Aplus → IsPowerBounded a)
    (p : P.Presentation) (hp : Admissible p) {U V : Opens ↥(spa Aplus)}
    (hu : U ∈ spaRationalOpens Aplus) (hv : V ∈ spaRationalOpens Aplus)
    (hU : U ≤ opens Aplus p) (hV : V ≤ opens Aplus p) :
    letI := locUniformSpace P p.num p.den _ p.hasDenominatorPower
    letI := isUniformAddGroup_locUniformSpace P p.num p.den _ p.hasDenominatorPower
    letI := isTopologicalRing_locUniformSpace P p.num p.den _ p.hasDenominatorPower
    let pull := locOpensComap P Aplus p.num p.den _ p.hasDenominatorPower
    Difference (completionLocalization P p.num p.den _ p.hasDenominatorPower) (pull U) (pull V) →
      Difference P U V := by
  let _ := locUniformSpace P p.num p.den _ p.hasDenominatorPower
  have _ := isUniformAddGroup_locUniformSpace P p.num p.den _ p.hasDenominatorPower
  have _ := isTopologicalRing_locUniformSpace P p.num p.den _ p.hasDenominatorPower
  have _ : IsHuberRing A := ⟨⟨P⟩⟩
  have hO := inf_mem_spaRationalOpens hu hv
  have hw : U ⊓ V ≤ opens Aplus p := inf_le_left.trans hU
  have hu' := bijective_presentationLimitLocIso_hom P Aplus p.num p.den _ p.hasDenominatorPower
    hAplus hp hu hU
  have hv' := bijective_presentationLimitLocIso_hom P Aplus p.num p.den _ p.hasDenominatorPower
    hAplus hp hv hV
  have ho' := bijective_presentationLimitLocIso_hom P Aplus p.num p.den _ p.hasDenominatorPower
    hAplus hp hO hw
  intro pull h z
  have aux : ∀ (W : Opens ↥(spa (completedPlusSubring P Aplus p.num p.den _
            p.hasDenominatorPower))) (_ : W = pull U ⊓ pull V)
      (h₁ : W ≤ pull U) (h₂ : W ≤ pull V),
      Function.Surjective fun x : presentationLimit (P := completionLocalization P p.num p.den _
            p.hasDenominatorPower) _ (pull U) ×
          presentationLimit (P := completionLocalization P p.num p.den _
            p.hasDenominatorPower) _ (pull V) ↦
        (presentationLimitMap (P := completionLocalization P p.num p.den _ p.hasDenominatorPower)
          h₁).hom.val x.1 -
        (presentationLimitMap (P := completionLocalization P p.num p.den _ p.hasDenominatorPower)
          h₂).hom.val x.2 := by
    rintro W rfl _ _
    exact h
  have he : pull (U ⊓ V) = pull U ⊓ pull V := locOpensComap_inf ..
  obtain ⟨⟨y₁, y₂⟩, hy⟩ := aux _ he (he.le.trans inf_le_left) (he.le.trans inf_le_right)
    ((presentationLimitLocIso P Aplus p.num p.den _ p.hasDenominatorPower hAplus hp _ hO
      hw).hom.hom.val z)
  obtain ⟨x₁, rfl⟩ := hu'.2 y₁
  obtain ⟨x₂, rfl⟩ := hv'.2 y₂
  refine ⟨(x₁, x₂), ho'.1 ?_⟩
  rw [map_sub, presentationLimitLocIso_hom_presentationLimitMap_apply P Aplus p.num p.den _
    p.hasDenominatorPower hAplus hp hu hO hU inf_le_left,
    presentationLimitLocIso_hom_presentationLimitMap_apply P Aplus p.num p.den _
    p.hasDenominatorPower hAplus hp hv hO hV inf_le_right]
  exact hy

/-- Ordinary sections on any two opens with a surjective difference. -/
theorem Difference.sections {P : PairOfDefinition A} {U V : Opens ↥(spa Aplus)}
    (h : Difference P U V)
    (z : (presentationLimitPresheafInCommRingCat P Aplus).obj (Opposite.op (U ⊓ V))) :
    ∃ (x : (presentationLimitPresheafInCommRingCat P Aplus).obj (Opposite.op U))
      (y : (presentationLimitPresheafInCommRingCat P Aplus).obj (Opposite.op V)),
      (presentationLimitPresheafInCommRingCat P Aplus).map
        (homOfLE (inf_le_left : U ⊓ V ≤ U)).op x -
      (presentationLimitPresheafInCommRingCat P Aplus).map
        (homOfLE (inf_le_right : U ⊓ V ≤ V)).op y = z := by
  let ι (W : Opens ↥(spa Aplus)) :=
    eqToHom (presentationLimitPresheafInCommRingCat_obj P Aplus (Opposite.op W))
  have hι (W : Opens ↥(spa Aplus)) := ConcreteCategory.bijective_of_isIso (ι W)
  obtain ⟨⟨u, v⟩, huv⟩ := h (ι _ z)
  obtain ⟨x, rfl⟩ := (hι U).2 u
  obtain ⟨y, rfl⟩ := (hι V).2 v
  refine ⟨x, y, (hι _).1 ?_⟩
  unfold ι
  rw [map_sub, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    presentationLimitPresheafInCommRingCat_map, presentationLimitPresheafInCommRingCat_map]
  exact huv

theorem Difference.sections_on {P : PairOfDefinition A} {U V W : Opens ↥(spa Aplus)}
    (h : Difference P U V) (he : W = U ⊓ V)
    (z : (presentationLimitPresheafInCommRingCat P Aplus).obj (Opposite.op W)) :
    ∃ (x : (presentationLimitPresheafInCommRingCat P Aplus).obj (Opposite.op U))
      (y : (presentationLimitPresheafInCommRingCat P Aplus).obj (Opposite.op V)),
      (presentationLimitPresheafInCommRingCat P Aplus).map
        (homOfLE (he.le.trans inf_le_left)).op x -
      (presentationLimitPresheafInCommRingCat P Aplus).map
        (homOfLE (he.le.trans inf_le_right)).op y = z := by
  subst W
  exact h.sections z

theorem opens_overlap (p : P.Presentation) (c : Aˣ) (a b : A) :
    opens Aplus (overlap p c a b) =
    opens Aplus (branch p c a b) ⊓ opens Aplus (branch p c b a) :=
  spaBasicOpen_commonRefinement ..

theorem opens_union {p : P.Presentation} {c : Aˣ} {b : A}
    (h : Lower Aplus p c b) (a : A) :
    opens Aplus (branch p c a b) ⊔ opens Aplus (branch p c b a) = opens Aplus p := by
  ext x
  obtain ⟨hl, hr, _⟩ := domains Aplus h a
  simp only [SetLike.mem_coe, Opens.mem_sup, mem_opens, hl, hr, Set.mem_ofPred_eq,
    ← and_or_left, le_total, and_true]

end Transport

section Branch

variable {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  {P : PairOfDefinition A} {Aplus : Subring A}
  (hAplus : ∀ ⦃a⦄, a ∈ Aplus → IsPowerBounded a)
  {p : P.Presentation} {c : Aˣ} {b : A}

include hAplus

theorem branch_difference (hp : Admissible p) (hb : b ∣ p.den)
    (h : Lower Aplus p c b) (a : A) :
    Difference P (opens Aplus (branch p c a b)) (opens Aplus (branch p c b a)) := by
  let _ := locUniformSpace P p.num p.den _ p.hasDenominatorPower
  have _ := isUniformAddGroup_locUniformSpace P p.num p.den _ p.hasDenominatorPower
  have _ := isTopologicalRing_locUniformSpace P p.num p.den _ p.hasDenominatorPower
  obtain ⟨hl, hr⟩ := opens_branch Aplus h a
  refine difference_of_localization P hAplus p hp
    (spaBasicOpen_mem_spaRationalOpens (admissible_branch hp ..))
    (spaBasicOpen_mem_spaRationalOpens (admissible_branch hp ..))
    (hl.le.trans inf_le_left) (hr.le.trans inf_le_left) ?_
  obtain ⟨hl', hr', _⟩ := laurent Aplus hb h a
  rw [hl', hr']
  exact laurent_difference _ (isPowerBounded_of_mem_completedPlusSubring P Aplus hAplus
    p.num p.den _ p.hasDenominatorPower) _

/-- On the two branches of any Laurent cut, ordinary sections surject onto
sections on their intersection by the difference of restrictions. -/
theorem branch_sections (hp : Admissible p) (hb : b ∣ p.den)
    (h : Lower Aplus p c b) (a : A) :
    let U := opens Aplus (branch p c a b)
    let V := opens Aplus (branch p c b a)
    let O := presentationLimitPresheafInCommRingCat P Aplus
    ∀ z : O.obj (Opposite.op (U ⊓ V)),
      ∃ (x : O.obj (Opposite.op U)) (y : O.obj (Opposite.op V)),
        O.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op x -
        O.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op y = z :=
  (branch_difference hAplus hp hb h a).sections

/-- The same result with the intersection expressed by the specific overlap
presentation used in the Laurent tree. -/
theorem overlap_sections (hp : Admissible p) (hb : b ∣ p.den)
    (h : Lower Aplus p c b) (a : A) :
    let U := opens Aplus (branch p c a b)
    let V := opens Aplus (branch p c b a)
    let W := opens Aplus (overlap p c a b)
    let he : W = U ⊓ V := opens_overlap P p c a b
    let O := presentationLimitPresheafInCommRingCat P Aplus
    ∀ z : O.obj (Opposite.op W),
      ∃ (x : O.obj (Opposite.op U)) (y : O.obj (Opposite.op V)),
        O.map (homOfLE (he.le.trans inf_le_left)).op x -
        O.map (homOfLE (he.le.trans inf_le_right)).op y = z :=
  (branch_difference hAplus hp hb h a).sections_on (opens_overlap P p c a b)

end Branch

end ScottishThirtyNine.Laurent
end
