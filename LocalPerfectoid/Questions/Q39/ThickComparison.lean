module
public import LocalPerfectoid.Questions.Q39.Thick
public import LocalPerfectoid.Questions.Q39.Leray

/-! # Thickened chart cohomology and sheaf cohomology in every degree -/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts.Thick

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex
  TauCeti.CategoryTheory Inverse
open Ordered.SectionsIso (Full K projection full_ext)

variable {X : TopCat.{0}} {R α : Type} [CommRing R] {f : α → R} {π : R} {m : ℕ}
  {U : α → Opens X} {F : Ab X}

theorem ordered_value [Finite α] [LinearOrder α] (f : α → R) (π : R) (m n : ℕ) :
    Function.Bijective (fun x : C f π m n ↦
      fun t : Ordered.Index α (n + 1) ↦ value f π m t.val x) := by
  constructor
  · intro x y he
    apply sub_eq_zero.mp
    have h (t : Ordered.Index α (n + 1)) : value f π m t.val (x - y) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr (congrFun he t)
    generalize x - y = z at h ⊢
    obtain ⟨w, rfl⟩ := (multiples f π m n).mkQ_surjective z
    choose a ha using fun t : Ordered.Index α (n + 1) ↦ (reduce_zero f π m _ _).mp
      ((value_mk f π m t.val w).symm.trans (h t))
    obtain ⟨v, hv⟩ := (Ordered.restrict_bijective f n).2 a
    apply (mk_eq_zero f π m _).mpr
    refine ⟨v, (Ordered.restrict_bijective f n).1 ?_⟩
    funext t
    change π ^ m • Ordered.restrict f _ v t = _
    rw [hv]
    exact ha t
  · intro z
    choose a ha using fun t : Ordered.Index α (n + 1) ↦ reduce_surj f π m t.val (z t)
    obtain ⟨v, hv⟩ := (Ordered.restrict_bijective f n).2 a
    refine ⟨mk f π m n v, ?_⟩
    funext t
    exact (congrArg (reduce f π m t.val) (congrFun hv t)).trans (ha t)

/-- It suffices to check face compatibility on sections before reduction. -/
structure SectionsIso (f : α → R) (π : R) (m : ℕ) (U : α → Opens X) (F : Ab X) where
  component : ∀ {n : ℕ} (t : Fin (n + 1) → α),
    reduced f π m t ≃+ F.obj.obj (op (∏ᶜ fun j ↦ U (t j)))
  face : ∀ {n : ℕ} (t : Fin (n + 2) → α) (i : Fin (n + 2)) (x : chart f (t ∘ i.succAbove)),
    component t (reduce f π m t ⟨Charts.face f t i x.val, face_regular f t i x.property⟩) =
      F.obj.map (Pi.lift fun j ↦ Pi.π (fun l ↦ U (t l)) (i.succAbove j)).op
        (component (t ∘ i.succAbove) (reduce f π m _ x))

namespace SectionsIso

variable (E : SectionsIso f π m U F)

def eval {n : ℕ} (t : Fin (n + 1) → α) :
    C f π m n →+ F.obj.obj (op (∏ᶜ fun j ↦ U (t j))) :=
  (E.component t).toAddMonoidHom.comp (value f π m t)

def full (n : ℕ) : C f π m n →+ (Full U F).X n :=
  (Pi.lift (P := AddCommGrpCat.of (C f π m n))
    (f := fun a : Fin (n + 1) → α ↦ F.obj.obj (op (∏ᶜ fun j ↦ U (a j))))
    (fun t ↦ AddCommGrpCat.ofHom (E.eval t))).hom

theorem full_π {n : ℕ} (x : C f π m n) (t : Fin (n + 1) → α) :
    projection U F t (E.full n x) = E.component t (value f π m t x) :=
  ConcreteCategory.congr_hom (Pi.lift_comp_π
    (f := fun a : Fin (n + 1) → α ↦ F.obj.obj (op (∏ᶜ fun j ↦ U (a j))))
    (fun t ↦ AddCommGrpCat.ofHom (E.eval t)) t) x

variable [Finite α]

theorem integralD_entry {n : ℕ} (x : regularAlt f (n + 1)) (t : Fin (n + 2) → α) :
    entry f t (integralD f n x) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
        (⟨Charts.face f t i (x.val (t ∘ i.succAbove)), face_regular f t i
          (x.property.1 _)⟩ : chart f t) := by
  apply Subtype.ext
  change delta f x.val t = (chart f t).val _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul, zsmul_eq_mul]
  simp

private theorem zsmul_eval {M N : AddCommGrpCat} (n : ℤ) (a : M ⟶ N) (x : M) :
    (n • a) x = n • a x := by
  change (n • a).hom x = _
  rw [AddCommGrpCat.hom_zsmul, AddMonoidHom.zsmul_apply]

theorem full_D {n : ℕ} (x : C f π m n) :
    ((Full U F).d n (n + 1)).hom (E.full n x) = E.full (n + 1) (D f π m n x) := by
  obtain ⟨x, rfl⟩ := (show Function.Surjective (Thick.mk f π m n) from
    (multiples f π m n).mkQ_surjective) x
  apply full_ext
  intro t
  rw [full_π, D_mk, value_mk, integralD_entry, map_sum, map_sum]
  change (((Full U F).d n (n + 1)) ≫ projection U F t) (E.full n (Thick.mk f π m n x)) = _
  erw [cechComplexFunctor_obj_d_comp_π U F.obj n t, AddCommGrpCat.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  erw [map_zsmul, map_zsmul, E.face t i (entry f (t ∘ i.succAbove) x), zsmul_eval]
  exact congrArg ((-1 : ℤ) ^ i.val • ·) (congrArg (F.obj.map _)
    (E.full_π (Thick.mk f π m n x) (t ∘ i.succAbove)))

variable [LinearOrder α]

def ordered (n : ℕ) : C f π m n →+ (K U F).X n :=
  (((toStrictMonoCechComplex U).app F.obj).f n).hom.comp (E.full n)

omit [Finite α] in
theorem ordered_π {n : ℕ} (x : C f π m n) (t : Ordered.Index α (n + 1)) :
    strictMonoCechComplexπ U F.obj t (E.ordered n x) =
      E.component t.val (value f π m t.val x) :=
  (ConcreteCategory.congr_hom (toStrictMonoCechComplex_app_f_π U F.obj n t)
    (E.full n x)).trans (E.full_π x t.val)

theorem ordered_bijective (n : ℕ) : Function.Bijective (E.ordered n) := by
  constructor
  · intro x y he
    apply (ordered_value f π m n).1
    funext t
    apply (E.component t.val).injective
    rw [← ordered_π, ← ordered_π, he]
  intro z
  obtain ⟨x, hx⟩ := (ordered_value f π m n).2
    (fun t ↦ (E.component t.val).symm (strictMonoCechComplexπ U F.obj t z))
  refine ⟨x, Ordered.SectionsIso.ext _ _ fun t ↦ ?_⟩
  rw [ordered_π, show value f π m t.val x = _ from congrFun hx t, AddEquiv.apply_symm_apply]

theorem ordered_D {n : ℕ} (x : C f π m n) :
    ((K U F).d n (n + 1)).hom (E.ordered n x) = E.ordered (n + 1) (D f π m n x) :=
  (ConcreteCategory.congr_hom (((toStrictMonoCechComplex U).app F.obj).comm n (n + 1))
    (E.full n x)).trans
      (congrArg (((toStrictMonoCechComplex U).app F.obj).f (n + 1)) (E.full_D x))

theorem cycle_exists {n : ℕ} (z : Z f π m n) :
    ∃ y : (K U F).cycles n, ((K U F).iCycles n).hom y = E.ordered n z.val := by
  apply addCommGrpCat_exists_iCycles_eq _ (m := n + 1) (by simp)
  rw [E.ordered_D, show D f π m n z.val = 0 from z.property, map_zero]

def cycle (n : ℕ) : Z f π m n →+ (K U F).cycles n where
  toFun z := (E.cycle_exists z).choose
  map_zero' := by
    apply addCommGrpCat_iCycles_injective
    rw [(E.cycle_exists _).choose_spec, map_zero, Submodule.coe_zero, map_zero]
  map_add' z w := by
    apply addCommGrpCat_iCycles_injective
    rw [(E.cycle_exists _).choose_spec, Submodule.coe_add, map_add, map_add,
      (E.cycle_exists _).choose_spec, (E.cycle_exists _).choose_spec]

theorem cycle_apply {n : ℕ} (z : Z f π m n) :
    ((K U F).iCycles n).hom (E.cycle n z) = E.ordered n z.val :=
  (E.cycle_exists z).choose_spec

theorem cycle_surjective (n : ℕ) : Function.Surjective (E.cycle n) := by
  intro z
  obtain ⟨x, hx⟩ := (E.ordered_bijective n).2 (((K U F).iCycles n).hom z)
  have h : D f π m n x = 0 := by
    apply (E.ordered_bijective (n + 1)).1
    rw [← E.ordered_D, hx, addCommGrpCat_d_iCycles_apply, map_zero]
  refine ⟨⟨x, h⟩, addCommGrpCat_iCycles_injective _ _ ?_⟩
  exact (E.cycle_apply _).trans hx

def classMap (n : ℕ) : Z f π m n →+ (K U F).homology n :=
  ((K U F).homologyπ n).hom.comp (E.cycle n)

theorem classMap_eq_zero {n : ℕ} (z : Z f π m n) :
    E.classMap n z = 0 ↔ cls f π m n z = 0 := by
  cases n with
  | zero =>
    refine (addCommGrpCat_homologyπ_eq_zero_iff (K U F) (m := 0)
      (by simp) (E.cycle 0 z)).trans ?_
    rw [E.cycle_apply, cls_zero_iff]
    have he : (K U F).d 0 0 = 0 := (K U F).shape _ _ (by simp)
    constructor
    · rintro ⟨x, hx⟩
      rw [he] at hx
      apply Subtype.ext
      exact (E.ordered_bijective 0).1 (hx.symm.trans (map_zero _).symm)
    · rintro rfl
      exact ⟨0, by rw [map_zero, Submodule.coe_zero, map_zero]⟩
  | succ n =>
    refine (addCommGrpCat_homologyπ_eq_zero_iff (K U F) (m := n)
      (by simp) (E.cycle (n + 1) z)).trans ?_
    rw [E.cycle_apply, cls_succ_iff]
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨x, rfl⟩ := (E.ordered_bijective n).2 y
      rw [E.ordered_D] at hy
      exact ⟨x, (E.ordered_bijective (n + 1)).1 hy⟩
    · rintro ⟨x, hx⟩
      exact ⟨_, (E.ordered_D x).trans (congrArg (E.ordered _) hx)⟩

def toOrdered (n : ℕ) : H f π m n →+ (K U F).homology n :=
  QuotientAddGroup.lift (boundaries f π m n).toAddSubgroup (E.classMap n)
    (fun z hz ↦ (E.classMap_eq_zero z).mpr ((Submodule.Quotient.mk_eq_zero _).mpr hz))

theorem toOrdered_cls {n : ℕ} (z : Z f π m n) :
    E.toOrdered n (cls f π m n z) = E.classMap n z := rfl

theorem toOrdered_bijective (n : ℕ) : Function.Bijective (E.toOrdered n) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro z
    obtain ⟨x, rfl⟩ := (boundaries f π m n).mkQ_surjective z
    exact (E.classMap_eq_zero _).mp
  · intro z
    obtain ⟨y, rfl⟩ := addCommGrpCat_homologyπ_surjective _ _ z
    obtain ⟨x, rfl⟩ := E.cycle_surjective _ y
    exact ⟨_, E.toOrdered_cls x⟩

def cechEquiv (n : ℕ) : H f π m n ≃+ (Full U F).homology n :=
  (AddEquiv.ofBijective _ (E.toOrdered_bijective n)).trans
    (asIso (homologyMap ((toStrictMonoCechComplex U).app F.obj) n)).symm.addCommGroupIsoToAddEquiv

/-- The unaugmented comparison includes degree zero. -/
def sheafEquiv (hU : ⨆ i, U i = ⊤) (hF : Leray.acyclic U F) (n : ℕ) :
    H f π m n ≃+ F.H n :=
  (E.cechEquiv n).trans
    (TauCeti.Topology.homologyCechComplexIsoH U hU F hF n).addCommGroupIsoToAddEquiv

end SectionsIso
end ScottishThirtyNine.Charts.Thick
end

/-! # Pullback and scalars on thickened chart cohomology -/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts.Thick.SectionsIso

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex
  TauCeti.CategoryTheory Inverse
open Ordered.SectionsIso (Full K projection full_ext change tupleMap projectionCover)

variable {X Y : TopCat.{0}} {R α β : Type} [CommRing R] {f : α → R} {π : R} {m : ℕ}
  {U : α → Opens X} {F : Ab X} (E : SectionsIso f π m U F) [Finite α]

theorem full_closed {n : ℕ} (z : Z f π m n) :
    ((Full U F).d n (n + 1)).hom (E.full n z.val) = 0 := by
  rw [E.full_D, show D f π m n z.val = 0 from z.property, map_zero]

def fullCycle {n : ℕ} (z : Z f π m n) : (Full U F).cycles n :=
  (addCommGrpCat_exists_iCycles_eq _ (m := n + 1) (by simp) _ (E.full_closed z)).choose

theorem fullCycle_apply {n : ℕ} (z : Z f π m n) :
    ((Full U F).iCycles n).hom (E.fullCycle z) = E.full n z.val :=
  (addCommGrpCat_exists_iCycles_eq _ (m := n + 1) (by simp) _ (E.full_closed z)).choose_spec

variable [LinearOrder α]

theorem cyclesMap_fullCycle {n : ℕ} (z : Z f π m n) :
    (cyclesMap ((toStrictMonoCechComplex U).app F.obj) n).hom (E.fullCycle z) =
      E.cycle n z := by
  apply addCommGrpCat_iCycles_injective
  rw [addCommGrpCat_iCycles_cyclesMap_apply, fullCycle_apply, cycle_apply]
  rfl

theorem cechEquiv_cls {n : ℕ} (z : Z f π m n) :
    E.cechEquiv n (cls f π m n z) = ((Full U F).homologyπ n).hom (E.fullCycle z) := by
  let e := asIso (homologyMap ((toStrictMonoCechComplex U).app F.obj) n)
  apply (ConcreteCategory.bijective_of_isIso e.hom).1
  change e.hom (e.inv (E.toOrdered n (cls f π m n z))) =
    (homologyMap ((toStrictMonoCechComplex U).app F.obj) n).hom _
  refine (ConcreteCategory.congr_hom e.inv_hom_id _).trans ?_
  change E.toOrdered n (cls f π m n z) = _
  rw [toOrdered_cls, addCommGrpCat_homologyMap_homologyπ_apply, cyclesMap_fullCycle]
  rfl

variable {g : β → R} {V : β → Opens Y} {G : Ab Y}

theorem map_class [Finite β] [LinearOrder β] {l : ℕ} (E' : SectionsIso g π l V G)
    (φ : Full U F ⟶ Full V G) {n : ℕ} (x : Z f π m n) (y : Z g π l n)
    (he : (φ.f n).hom (E.full n x.val) = E'.full n y.val) :
    (homologyMap φ n).hom (E.cechEquiv n (cls f π m n x)) =
      E'.cechEquiv n (cls g π l n y) := by
  rw [cechEquiv_cls, cechEquiv_cls, addCommGrpCat_homologyMap_homologyπ_apply]
  apply congrArg
  apply addCommGrpCat_iCycles_injective
  rw [addCommGrpCat_iCycles_cyclesMap_apply, fullCycle_apply, fullCycle_apply, he]

theorem sheafEquiv_smul (hU : ⨆ i, U i = ⊤) (hF : Leray.acyclic U F)
    (n : ℕ) (r : R) (a : F ⟶ F)
    (ha : ∀ (t : Fin (n + 1) → α) (x : reduced f π m t),
      a.hom.app (op (∏ᶜ fun j ↦ U (t j))) (E.component t x) = E.component t (r • x))
    (z : H f π m n) :
    E.sheafEquiv hU hF n (r • z) = Sheaf.H.map a n (E.sheafEquiv hU hF n z) := by
  obtain ⟨x, rfl⟩ := (boundaries f π m n).mkQ_surjective z
  let φ := (cechComplexFunctor U).map a.hom
  have e : (φ.f n).hom (E.full n x.val) = E.full n (r • x.val) := by
    apply full_ext
    intro t
    rw [full_π, value_smul]
    refine (ConcreteCategory.congr_hom
      (cechComplexFunctor_map_f_π U F.obj a.hom n t) (E.full n x.val)).trans ?_
    exact (congrArg (a.hom.app _) (E.full_π x.val t)).trans (ha t _)
  let c := TauCeti.Topology.homologyCechComplexIsoH U hU F hF n
  refine Eq.trans (congrArg c.hom (E.map_class E φ x (r • x) e).symm) ?_
  exact ConcreteCategory.congr_hom
    (TauCeti.Topology.homologyMap_comp_homologyCechComplexIsoH_hom U hU hF hF a n) _

variable {h : β → R} {W : α × β → Opens Y}
  (E' : SectionsIso (combine f h) π m W G)
  (p : Y ⟶ X) (a : F ⟶ (push p).obj G)
  (hp : ∀ i, W i ≤ (Opens.map p).obj (U i.1))

/-- Pullback compatibility is needed only for the images of ordinary
chart elements in the quotients. -/
def compatible (hp : ∀ i, W i ≤ (Opens.map p).obj (U i.1)) (n : ℕ) : Prop :=
  ∀ (t : Fin (n + 1) → α × β) (x : chart f (Prod.fst ∘ t))
    (y : chart (combine f h) t), y.val = project f h t x.val →
    tupleMap p a.hom hp t (E.component (Prod.fst ∘ t) (reduce f π m _ x)) =
      E'.component t (reduce (combine f h) π m t y)

omit [LinearOrder α] in
theorem change_full {n : ℕ} (hc : E.compatible E' p a hp n) (x : C f π m n) :
    ((change p a.hom hp).f n).hom (E.full n x) =
      E'.full n (pull f h π m n x) := by
  obtain ⟨x, rfl⟩ := (multiples f π m n).mkQ_surjective x
  apply full_ext
  intro t
  rw [full_π, pull_mk, value_mk]
  refine (ConcreteCategory.congr_hom
    (p.cechComplexPullback_comp_cechComplexMap_f_π U a.hom (projectionCover p hp)
      n t) (E.full n (Thick.mk f π m n x))).trans ?_
  exact (congrArg (tupleMap p a.hom hp t) (E.full_π (Thick.mk f π m n x) (Prod.fst ∘ t))).trans
    (hc t (entry f _ x) (entry _ t (integralPull f h n x)) rfl)

variable [Finite β] [LinearOrder (α × β)]

theorem change_classes (n : ℕ) (hc : E.compatible E' p a hp n) (z : H f π m n) :
    (homologyMap (change p a.hom hp) n).hom (E.cechEquiv n z) =
      E'.cechEquiv n (pullClasses f h π m n z) := by
  obtain ⟨x, rfl⟩ := (boundaries f π m n).mkQ_surjective z
  exact E.map_class E' (change p a.hom hp) x (pullCycles f h π m n x)
    (E.change_full E' p a hp hc x.val)

theorem sheafEquiv_restrict (hU : ⨆ i, U i = ⊤) (hW : ⨆ i, W i = ⊤)
    (hF : Leray.acyclic U F) (hG : Leray.acyclic W G)
    (n : ℕ) (hc : E.compatible E' p a hp n) (z : H f π m n) :
    E'.sheafEquiv hW hG n (pullClasses f h π m n z) =
      whole p a n (E.sheafEquiv hU hF n z) := by
  let T := TauCeti.Topology.homologyCechComplexIsoH W hW G hG n
  refine (congrArg T.hom (E.change_classes E' p a hp n hc z).symm).trans ?_
  exact ConcreteCategory.congr_hom
    (Leray.natural p (projectionCover p hp) hU hW n hF hG a) (E.cechEquiv n z)

end ScottishThirtyNine.Charts.Thick.SectionsIso
end

/-! # Comparing global functions in boundedness tests -/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts.Thick

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex
  TauCeti.CategoryTheory Inverse
open Ordered.SectionsIso (Full K projection full_ext)

variable {X : TopCat.{0}} {R α : Type} [CommRing R] (f : α → R) (π : R) (m : ℕ)
  {U : α → Opens X} {F : Ab X} [Finite α]

def reduceClosed (n : ℕ) : closed f (n + 1) →ₗ[R] Z f π m n where
  toFun x := ⟨mk f π m _ ⟨x.val, x.property.1⟩, by
    apply LinearMap.mem_ker.mpr
    rw [D_mk, show integralD f n ⟨x.val, x.property.1⟩ = 0 from Subtype.ext x.property.2, map_zero]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def reduceGlobal : closed f 1 →ₗ[R] H f π m 0 :=
  (cls f π m 0).comp (reduceClosed f π m 0)

/-- Constant arrays before reduction. -/
def integralConstant (r : R) : closed f 1 :=
  ⟨fun t ↦ algebraMap R (Loc f t) r, by
    refine ⟨⟨fun t ↦ Subalgebra.algebraMap_mem _ _, ?_⟩, ?_⟩
    · intro t u e
      cases e with | later _ e => cases e
    · apply LinearMap.mem_ker.mpr
      funext t
      change delta f (fun u : Fin 1 → α ↦ algebraMap R (Loc f u) r) t = 0
      simp [delta, Fin.sum_univ_two, face_map]⟩

def constant (r : R) : H f π m 0 := reduceGlobal f π m (integralConstant f r)

theorem pull_constant {β : Type} [Finite β] (h : β → R) (r : R) :
    pullClasses f h π m 0 (constant f π m r) = constant (combine f h) π m r := by
  apply congrArg (cls (combine f h) π m 0)
  apply Subtype.ext
  apply congrArg (Thick.mk (combine f h) π m 0)
  apply Subtype.ext
  funext t
  exact project_map f h t r

namespace SectionsIso

variable {f π m} (E : SectionsIso f π m U F) [LinearOrder α]

/-- If a section restricts to the specified reduced tuple entries, then the
degree-zero comparison sends their class to this section. -/
theorem degree_zero (hU : ⨆ i, U i = ⊤) (hF : Leray.acyclic U F)
    (z : Z f π m 0) (s : F.obj.obj (op ⊤))
    (hs : ∀ t : Fin 1 → α, F.obj.map (isTerminalTop.from (∏ᶜ fun j ↦ U (t j))).op s =
      E.component t (value f π m t z.val)) :
    Sheaf.H.equiv₀ F isTerminalTop (E.sheafEquiv hU hF 0 (cls f π m 0 z)) = s := by
  let c := ComplexShape.up ℕ
  let A := F.obj.obj (op ⊤)
  let L := (single AddCommGrpCat c 0).obj A
  let u := (singleObjCyclesSelfIso c 0 A).inv s
  let r := cechAugmentation U isTerminalTop F.obj
  have hu : (L.iCycles 0).hom u = s :=
    ConcreteCategory.congr_hom (singleObjCyclesSelfIso_inv_iCycles c 0 A) s
  have hy : (cyclesMap r 0).hom u = E.fullCycle z := by
    apply addCommGrpCat_iCycles_injective
    rw [addCommGrpCat_iCycles_cyclesMap_apply, hu, fullCycle_apply]
    apply full_ext
    intro t
    rw [full_π]
    exact (ConcreteCategory.congr_hom
      (cechAugmentation_f_zero_comp_π U isTerminalTop F.obj t) s).trans (hs t)
  have h : E.cechEquiv 0 (cls f π m 0 z) =
      (homologyMap r 0).hom ((L.homologyπ 0).hom u) := by
    rw [cechEquiv_cls, addCommGrpCat_homologyMap_homologyπ_apply, hy]
  change Sheaf.H.equiv₀ F isTerminalTop
    ((TauCeti.Topology.homologyCechComplexIsoH U hU F hF 0).hom (E.cechEquiv 0 _)) = _
  rw [TauCeti.Topology.homologyCechComplexIsoH_zero, h]
  have e := ConcreteCategory.congr_hom
    (TauCeti.Topology.homologyMap_cechAugmentation_comp_homologyZeroCechIso_hom U hU F)
    ((L.homologyπ 0).hom u)
  refine (congrArg (Sheaf.H.equiv₀ F isTerminalTop) e).trans ?_
  have he : (singleObjHomologySelfIso c 0 A).hom ((L.homologyπ 0).hom u) = s :=
    (ConcreteCategory.congr_hom (homologyπ_singleObjHomologySelfIso_hom c 0 A) u).trans
      (ConcreteCategory.congr_hom (singleObjCyclesSelfIso c 0 A).inv_hom_id s)
  exact (Sheaf.H.equiv₀ F isTerminalTop).apply_symm_apply _ |>.trans he

theorem sheafEquiv_constant (hU : ⨆ i, U i = ⊤) (hF : Leray.acyclic U F)
    (r : R) (s : F.H 0)
    (hs : ∀ t : Fin 1 → α, F.obj.map (isTerminalTop.from (∏ᶜ fun j ↦ U (t j))).op
      (Sheaf.H.equiv₀ F isTerminalTop s) =
      E.component t (reduce f π m t (algebraMap R (chart f t) r))) :
    E.sheafEquiv hU hF 0 (constant f π m r) = s := by
  apply (Sheaf.H.equiv₀ F isTerminalTop).injective
  exact E.degree_zero hU hF (reduceClosed f π m 0 (integralConstant f r)) _ hs

end SectionsIso
end ScottishThirtyNine.Charts.Thick
end
