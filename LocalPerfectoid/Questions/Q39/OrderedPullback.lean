module
public import LocalPerfectoid.Questions.Q39.Ordered
public import LocalPerfectoid.Questions.Q39.Refinement
public import TauCeti.Topology.Sheaves.Cech.Pullback

/-! # Component formulas and naturality of the chart comparison -/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts.Ordered.SectionsIso
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
  TauCeti.CategoryTheory HomologicalComplex

variable {X : TopCat.{0}} {R α : Type} [CommRing R] {f : α → R}
  {U : α → Opens X} {F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}}
  (E : SectionsIso f U F)

abbrev Full (U : α → Opens X)
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) :=
  (cechComplexFunctor U).obj F.obj

abbrev projection {n : ℕ} (U : α → Opens X)
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) (t : Fin (n + 1) → α) :
    (Full U F).X n ⟶ F.obj.obj (op (∏ᶜ fun j ↦ U (t j))) :=
  Pi.π (fun a : Fin (n + 1) → α ↦ F.obj.obj (op (∏ᶜ fun j ↦ U (a j)))) t

theorem full_ext {n : ℕ} (x y : (Full U F).X n)
    (h : ∀ t, projection U F t x = projection U F t y) : x = y := by
  apply AddCommGrpCat.asHom_injective
  refine Pi.hom_ext _ _ ?_
  intro t
  apply AddCommGrpCat.int_hom_ext
  change projection U F t (AddCommGrpCat.asHom x (1 : ℤ)) =
    projection U F t (AddCommGrpCat.asHom y (1 : ℤ))
  simpa using h t

def value {n : ℕ} (z : closed f (n + 1)) (t : Fin (n + 1) → α) : chart f t :=
  ⟨z.val t, z.property.1.1 t⟩

/-- Evaluate on every tuple of the unnormalized Čech complex. -/
def full {n : ℕ} (z : closed f (n + 1)) : (Full U F).X n :=
  (Pi.lift (f := fun a : Fin (n + 1) → α ↦ F.obj.obj (op (∏ᶜ fun j ↦ U (a j))))
    (fun t ↦ AddCommGrpCat.asHom (E.component t (value z t)))) (1 : ℤ)

theorem full_π {n : ℕ} (z : closed f (n + 1)) (t : Fin (n + 1) → α) :
    projection U F t (E.full z) = E.component t (value z t) := by
  have h := ConcreteCategory.congr_hom (Pi.lift_comp_π
    (f := fun a : Fin (n + 1) → α ↦ F.obj.obj (op (∏ᶜ fun j ↦ U (a j))))
    (fun t ↦ AddCommGrpCat.asHom (E.component t (value z t))) t) (1 : ℤ)
  exact h.trans (by simp)

theorem delta_zero {n : ℕ} (z : closed f (n + 1)) (t : Fin (n + 2) → α) :
    (∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
        (⟨Charts.face f t i (z.val (t ∘ i.succAbove)), face_regular f t i
          (z.property.1.1 _)⟩ : chart f t)) = 0 := by
  apply Subtype.ext
  change (chart f t).val _ = (0 : Loc f t)
  rw [map_sum]
  refine Eq.trans ?_ (congrFun (show delta f z.val = 0 from z.property.2) t)
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul, zsmul_eq_mul]
  simp

private theorem zsmul_apply' {M N : AddCommGrpCat} (n : ℤ) (a : M ⟶ N) (x : M) :
    (n • a) x = n • a x := by
  change (n • a).hom x = _
  rw [AddCommGrpCat.hom_zsmul, AddMonoidHom.zsmul_apply]

theorem full_closed {n : ℕ} (z : closed f (n + 1)) :
    ((Full U F).d n (n + 1)).hom (E.full z) = 0 := by
  apply full_ext
  intro t
  rw [map_zero, ← map_zero (E.component t), ← delta_zero z t, map_sum]
  change (((Full U F).d n (n + 1)) ≫ projection U F t) (E.full z) = _
  erw [cechComplexFunctor_obj_d_comp_π U F.obj n t, AddCommGrpCat.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  erw [map_zsmul, E.face t i (value z (t ∘ i.succAbove)), zsmul_apply']
  exact congrArg ((-1 : ℤ) ^ i.val • ·) (congrArg (F.obj.map _)
    (E.full_π z (t ∘ i.succAbove)))

def fullCycle {n : ℕ} (z : closed f (n + 1)) : (Full U F).cycles n :=
  (addCommGrpCat_exists_iCycles_eq _ (m := n + 1) (by simp) _ (E.full_closed z)).choose

theorem fullCycle_apply {n : ℕ} (z : closed f (n + 1)) :
    ((Full U F).iCycles n).hom (E.fullCycle z) = E.full z :=
  (addCommGrpCat_exists_iCycles_eq _ (m := n + 1) (by simp) _ (E.full_closed z)).choose_spec

variable [Finite α] [LinearOrder α]

theorem cyclesMap_fullCycle {n : ℕ} (z : closed f (n + 1)) :
    (cyclesMap ((toStrictMonoCechComplex U).app F.obj) n).hom (E.fullCycle z) =
      E.cycle n z := by
  apply addCommGrpCat_iCycles_injective
  rw [addCommGrpCat_iCycles_cyclesMap_apply, fullCycle_apply, cycle_apply]
  apply ext
  intro t
  rw [cochain_π]
  exact (ConcreteCategory.congr_hom (toStrictMonoCechComplex_app_f_π U F.obj n t)
    (E.full z)).trans (E.full_π z t.val)

theorem cechEquiv_mk {n : ℕ} (z : closed f (n + 2)) :
    E.cechEquiv n (Submodule.Quotient.mk z) =
      ((Full U F).homologyπ (n + 1)).hom (E.fullCycle z) := by
  let e := asIso (homologyMap ((toStrictMonoCechComplex U).app F.obj) (n + 1))
  apply (ConcreteCategory.bijective_of_isIso e.hom).1
  change e.hom (e.inv (E.toOrdered n (Submodule.Quotient.mk z))) =
    (homologyMap ((toStrictMonoCechComplex U).app F.obj) (n + 1)).hom _
  refine (ConcreteCategory.congr_hom e.inv_hom_id _).trans ?_
  change E.toOrdered n (Submodule.Quotient.mk z) = _
  rw [toOrdered_mk, addCommGrpCat_homologyMap_homologyπ_apply,
    cyclesMap_fullCycle]
  rfl

variable {Y : TopCat.{0}} {β : Type} {g : β → R} {V : β → Opens Y}
  {G : Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0}}

/-- To compare classes for any change of cover, spaces or coefficients
it suffices to check the map on tuple values. -/
theorem map_class [Finite β] [LinearOrder β] (E' : SectionsIso g V G)
    (φ : Full U F ⟶ Full V G) {n : ℕ} (x : closed f (n + 2)) (y : closed g (n + 2))
    (he : (φ.f (n + 1)).hom (E.full x) = E'.full y) :
    (homologyMap φ (n + 1)).hom (E.cechEquiv n (Submodule.Quotient.mk x)) =
      E'.cechEquiv n (Submodule.Quotient.mk y) := by
  rw [cechEquiv_mk, cechEquiv_mk, addCommGrpCat_homologyMap_homologyπ_apply]
  apply congrArg
  apply addCommGrpCat_iCycles_injective
  rw [addCommGrpCat_iCycles_cyclesMap_apply, fullCycle_apply, fullCycle_apply, he]

/-- Scalar actions are respected as soon as the section identifications
respect multiplication on each tuple. -/
theorem sheafEquiv_smul (hU : ⨆ i, U i = ⊤)
    (hF : ∀ s : Finset α, s.Nonempty → ∀ k, Subsingleton (F.H' (k + 1) (s.inf U)))
    (n : ℕ) (r : R) (a : F ⟶ F)
    (ha : ∀ (t : Fin (n + 2) → α) (x : chart f t),
      a.hom.app (op (∏ᶜ fun j ↦ U (t j))) (E.component t x) = E.component t (r • x))
    (z : H f (n + 1)) :
    E.sheafEquiv hU hF n (r • z) = Sheaf.H.map a (n + 1) (E.sheafEquiv hU hF n z) := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  let φ := (cechComplexFunctor U).map a.hom
  have e : (φ.f (n + 1)).hom (E.full x) = E.full (r • x) := by
    apply full_ext
    intro t
    rw [full_π]
    refine (ConcreteCategory.congr_hom
      (cechComplexFunctor_map_f_π U F.obj a.hom (n + 1) t) (E.full x)).trans ?_
    exact (congrArg (a.hom.app _) (E.full_π x t)).trans (ha t _)
  let c := TauCeti.Topology.homologyCechComplexIsoH U hU F hF (n + 1)
  refine Eq.trans (congrArg c.hom (E.map_class E φ x (r • x) e).symm) ?_
  exact ConcreteCategory.congr_hom
    (TauCeti.Topology.homologyMap_comp_homologyCechComplexIsoH_hom U hU hF hF a (n + 1)) _

section Refinements

variable {h : β → R} {W : α × β → Opens Y}
  (E' : SectionsIso (combine f h) W G)
  (p : Y ⟶ X) (a : F.obj ⟶ (TopCat.Presheaf.pushforward AddCommGrpCat p).obj G.obj)
  (hW : ∀ i, W i ≤ (Opens.map p).obj (U i.1))

def projectionCover {U : α → Opens X} {W : α × β → Opens Y}
    (p : Y ⟶ X) (hW : ∀ i, W i ≤ (Opens.map p).obj (U i.1)) :
    FormalCoproduct.mk _ W ⟶ FormalCoproduct.mk _ (fun i ↦ (Opens.map p).obj (U i)) :=
  ⟨Prod.fst, fun i ↦ homOfLE (hW i)⟩

def change (hW : ∀ i, W i ≤ (Opens.map p).obj (U i.1)) : Full U F ⟶ Full W G :=
  p.cechComplexPullback U a ≫ cechComplexMap G.obj (projectionCover p hW)

/-- The actual map on sections on a tuple in the refined cover. -/
def tupleMap (hW : ∀ i, W i ≤ (Opens.map p).obj (U i.1)) {k : ℕ}
    (t : Fin k → α × β) :
    F.obj.obj (op (∏ᶜ fun j ↦ U (t j).1)) ⟶ G.obj.obj (op (∏ᶜ fun j ↦ W (t j))) :=
  a.app _ ≫ G.obj.map (inv (piComparison (Opens.map p) fun j ↦ U (t j).1)).op ≫
    G.obj.map (Limits.Pi.map fun j ↦ homOfLE (hW (t j))).op

variable [Finite β] [LinearOrder (α × β)]

theorem change_classes (n : ℕ)
    (hc : ∀ (t : Fin (n + 2) → α × β) (x : chart f (Prod.fst ∘ t))
      (y : chart (combine f h) t), y.val = project f h t x.val →
      tupleMap p a hW t (E.component (Prod.fst ∘ t) x) = E'.component t y)
    (z : H f (n + 1)) :
    (homologyMap (change p a hW) (n + 1)).hom (E.cechEquiv n z) =
      E'.cechEquiv n (restrictClasses f h (n + 1) z) := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  refine E.map_class E' (change p a hW) x (restrictCycles f h (n + 2) x) ?_
  apply full_ext
  intro t
  rw [full_π]
  refine (ConcreteCategory.congr_hom
    (p.cechComplexPullback_comp_cechComplexMap_f_π U a (projectionCover p hW)
      (n + 1) t) (E.full x)).trans ?_
  exact (congrArg (tupleMap p a hW t) (E.full_π x (Prod.fst ∘ t))).trans
    (hc t _ (value (restrictCycles f h (n + 2) x) t) rfl)

end Refinements

end ScottishThirtyNine.Charts.Ordered.SectionsIso
end
