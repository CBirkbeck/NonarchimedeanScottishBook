module

public import LocalPerfectoid.Questions.Q39.Cohomology
public import TauCeti.Algebra.Homology.AddCommGrpCat.Basic
public import TauCeti.Algebra.Category.Grp.Preadditive
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Ordered.HomotopyEquiv
public import TauCeti.Topology.Sheaves.Cohomology.Instances
public import TauCeti.Topology.Sheaves.Leray.Basic
public import TauCeti.Data.Fin.Tuple.Sort
public import TauCeti.Data.Finset.Inversions

/-! # The alternating chart calculation and Leray comparison -/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts.Ordered

open scoped Classical

variable {R α : Type*} [CommRing R] {k : ℕ}

private theorem cons_swap (a : α) (t : Fin k → α) (i j : Fin k) :
    Fin.cons a t ∘ Equiv.swap i.succ j.succ = Fin.cons a (t ∘ Equiv.swap i j) := by
  funext x
  cases x using Fin.cases with
  | zero => simp [Equiv.swap_apply_def, (Fin.succ_ne_zero i).symm, (Fin.succ_ne_zero j).symm]
  | succ x =>
    simp only [Function.comp_apply, Equiv.swap_apply_def, Fin.succ_inj, Fin.cons_succ]
    split_ifs <;> simp

private theorem head_swap (a b : α) (t : Fin k → α) :
    Fin.cons a (Fin.cons b t) ∘ Equiv.swap 0 (Fin.succ 0) =
      Fin.cons b (Fin.cons a t) := by
  funext x
  cases x using Fin.cases with
  | zero => simp
  | succ x =>
    cases x using Fin.cases with
    | zero => simp
    | succ x =>
      rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
      (fun h ↦ Fin.succ_ne_zero _ (Fin.succ_inj.mp h))]
      simp

theorem adj_swap {t u : Fin k → α} (h : Adj t u) :
    ∃ i j : Fin k, j.val = i.val + 1 ∧ u = t ∘ Equiv.swap i j := by
  induction h with
  | swap a b t => exact ⟨0, Fin.succ 0, rfl, (head_swap a b t).symm⟩
  | @later j a v w _ ih =>
    obtain ⟨i, l, h, rfl⟩ := ih
    exact ⟨i.succ, l.succ, congrArg Nat.succ h, (cons_swap a v i l).symm⟩

theorem swap_adj (t : Fin (k + 1) → α) (i : Fin k) :
    Adj t (t ∘ Equiv.swap i.castSucc i.succ) := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    rw [← Fin.cons_self_tail t]
    generalize t 0 = a
    generalize Fin.tail t = u
    cases i using Fin.cases with
    | zero =>
      rw [← Fin.cons_self_tail u, Fin.castSucc_zero, head_swap]
      exact Adj.swap _ _ _
    | succ i =>
      rw [Fin.castSucc_succ, cons_swap]
      exact Adj.later a (ih u i)

variable [LinearOrder α]

/-- Signed extension of the increasing components at a common denominator. -/
def extend (x : Cochains R α k) : Cochains R α k := fun t ↦
  if Function.Injective t then
    (Equiv.Perm.sign (Tuple.sort t) : ℤ) • x (t ∘ Tuple.sort t) else 0

theorem extend_apply (x : Cochains R α k) {t : Fin k → α} (h : StrictMono t) :
    extend x t = x t := by
  have hs := (Tuple.strictMono_comp_perm_iff_sort_eq h.injective (Equiv.refl _)).mp h
  simp [extend, h.injective, hs]

theorem extend_alternates (x : Cochains R α k) : Alternates (extend x) := by
  apply (adj_iff _).mpr
  intro t u h
  obtain ⟨i, j, hij, rfl⟩ := adj_swap h
  by_cases ht : Function.Injective t
  · have hu := ht.comp (Equiv.swap i j).injective
    have hne : t i ≠ t j := ht.ne (by omega)
    constructor
    · intro he
      exact (hne (by simpa using congrFun he i)).elim
    have he := Tuple.comp_sort_eq_comp_sort_of_range_eq ht
      ((Equiv.swap i j).surjective.range_comp t).symm
    rw [extend, ite_eq_left ht, extend, ite_eq_left hu, Tuple.sign_sort_comp_swap hij hne, he]
    simp
  · have hu : ¬Function.Injective (t ∘ Equiv.swap i j) := by
      intro hu
      apply ht
      simpa [Function.comp_def] using hu.comp (Equiv.swap i j).injective
    simp [extend, ht, hu]

variable (f : α → R)

/-- A chart array is determined by its components on increasing tuples. -/
theorem alt_ext (z : regularAlt f (k + 1))
    (hz : ∀ t, StrictMono t → z.val t = 0) (t : Fin (k + 1) → α) : z.val t = 0 := by
  by_cases ht : StrictMono t
  · exact hz _ ht
  rw [Fin.strictMono_iff_lt_succ] at ht
  push Not at ht
  obtain ⟨i, hi⟩ := ht
  have ha := z.property.2 _ _ (swap_adj t i)
  rcases hi.eq_or_lt with h | h
  · apply ha.1
    funext j
    simp only [Function.comp_apply, Equiv.swap_apply_def]
    split_ifs with hj hj
    · rw [hj, h]
    · rw [hj, h]
    · rfl
  rw [ha.2, alt_ext z hz (t ∘ Equiv.swap i.castSucc i.succ), map_zero, neg_zero]
termination_by (Finset.univ.inversions t).card
decreasing_by
  exact Finset.card_inversions_comp_swap_lt
    (Finset.mem_inversions.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, Fin.castSucc_lt_succ, h⟩)

abbrev Index (α : Type*) [LinearOrder α] (k : ℕ) := {t : Fin k → α // StrictMono t}

def restrict (k : ℕ) : regularAlt f k →+ (∀ t : Index α k, ↥(chart f t.val)) where
  toFun z t := ⟨z.val t.val, z.property.1 _⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem restrict_bijective [Finite α] (k : ℕ) : Function.Bijective (restrict f (k + 1)) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    apply Subtype.ext
    funext t
    exact alt_ext f z (fun u hu ↦ congrArg Subtype.val (congrFun hz ⟨u, hu⟩)) t
  · intro z
    let w : Sections f (k + 1) := fun t ↦ if h : StrictMono t then (z ⟨t, h⟩).val else 0
    have hw : Regular f w := by
      intro t
      unfold w
      split
      · exact Subtype.property _
      · exact Subalgebra.zero_mem _
    obtain ⟨m, x, hx, he⟩ := (regular_iff f w).mp hw
    have h : IntegralArray (ideal f) m (extend x) := by
      intro t
      rw [extend]
      split
      · rw [zsmul_eq_mul]
        exact Ideal.mul_mem_left _ _ (hx _)
      · exact Submodule.zero_mem _
    refine ⟨⟨fraction f m (extend x), regular_fraction f h,
      alternating_fraction f m (extend_alternates x)⟩, ?_⟩
    funext t
    apply Subtype.ext
    change fraction f m (extend x) t.val = (z t).val
    have h' := congrFun he t.val
    simpa only [fraction, extend_apply x t.property, w, dite_eq_left t.property] using h'

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
  TauCeti.CategoryTheory

section Comparison

variable {X : TopCat.{0}} {R α : Type} [CommRing R] {f : α → R}
  {U : α → Opens X} {F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}}

/-- The section identifications on nonempty tuples, with compatibility on faces. -/
structure SectionsIso (f : α → R) (U : α → Opens X)
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) where
  component : ∀ {n : ℕ} (t : Fin (n + 1) → α),
    ↥(chart f t) ≃+ F.obj.obj (op (∏ᶜ fun j ↦ U (t j)))
  face : ∀ {n : ℕ} (t : Fin (n + 2) → α) (i : Fin (n + 2)) (x : chart f (t ∘ i.succAbove)),
    component t ⟨Charts.face f t i x.val, face_regular f t i x.property⟩ =
      F.obj.map (Pi.lift fun j ↦ Pi.π (fun l ↦ U (t l)) (i.succAbove j)).op
        (component (t ∘ i.succAbove) x)

namespace SectionsIso

variable (E : SectionsIso f U F) [LinearOrder α]

abbrev K (U : α → Opens X)
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) :=
  (strictMonoCechComplexFunctor U).obj F.obj

theorem ext {n : ℕ} (x y : (K U F).X n)
    (h : ∀ t, strictMonoCechComplexπ U F.obj t x = strictMonoCechComplexπ U F.obj t y) :
    x = y := by
  apply AddCommGrpCat.asHom_injective
  apply strictMonoCechComplexFunctor_obj_X_hom_ext U F.obj
  intro t
  apply AddCommGrpCat.int_hom_ext
  simpa using h t

def eval (n : ℕ) (t : Index α (n + 1)) :
    regularAlt f (n + 1) →+ F.obj.obj (op (∏ᶜ fun j ↦ U (t.val j))) where
  toFun z := E.component t.val (restrict f _ z t)
  map_zero' := map_zero (E.component t.val)
  map_add' x y := map_add (E.component t.val) (restrict f _ x t) (restrict f _ y t)

def cochain (n : ℕ) : regularAlt f (n + 1) →+ (K U F).X n :=
  (strictMonoCechComplexLift U F.obj (W := AddCommGrpCat.of (regularAlt f (n + 1)))
    (fun t ↦ AddCommGrpCat.ofHom (E.eval n t))).hom

theorem cochain_π {n : ℕ} (x : regularAlt f (n + 1)) (t : Index α (n + 1)) :
    strictMonoCechComplexπ U F.obj t (E.cochain n x) =
      E.component t.val (restrict f _ x t) :=
  ConcreteCategory.congr_hom (strictMonoCechComplexLift_π U F.obj
    (W := AddCommGrpCat.of (regularAlt f (n + 1)))
    (fun t ↦ AddCommGrpCat.ofHom (E.eval n t)) t) x

variable [Finite α]

theorem cochain_bijective (n : ℕ) : Function.Bijective (E.cochain n) := by
  constructor
  · intro x y h
    apply (restrict_bijective f n).1
    funext t
    apply (E.component t.val).injective
    rw [← cochain_π, ← cochain_π, h]
  intro y
  obtain ⟨x, hx⟩ := (restrict_bijective f n).2
    (fun t ↦ (E.component t.val).symm (strictMonoCechComplexπ U F.obj t y))
  refine ⟨x, ext _ _ fun t ↦ ?_⟩
  rw [cochain_π, hx, AddEquiv.apply_symm_apply]

def diff (f : α → R) {k : ℕ} (x : regularAlt f k) : regularAlt f (k + 1) :=
  ⟨d f _ x.val, (d_mem f x.property).1⟩

theorem diff_apply {n : ℕ} (x : regularAlt f (n + 1)) (t : Index α (n + 2)) :
    restrict f _ (diff f x) t =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
        (⟨Charts.face f t.val i (x.val (t.val ∘ i.succAbove)), face_regular f t.val i
          (x.property.1 _)⟩ : chart f t.val) := by
  apply Subtype.ext
  change delta f x.val t.val = (chart f t.val).val _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul, zsmul_eq_mul]
  simp

private theorem zsmul_eval {M N : AddCommGrpCat} (n : ℤ) (a : M ⟶ N) (x : M) :
    (n • a) x = n • a x := by
  change (n • a).hom x = _
  rw [AddCommGrpCat.hom_zsmul, AddMonoidHom.zsmul_apply]

theorem cochain_diff {n : ℕ} (x : regularAlt f (n + 1)) :
    ((K U F).d n (n + 1)).hom (E.cochain n x) = E.cochain (n + 1) (diff f x) := by
  apply ext
  intro t
  rw [E.cochain_π, diff_apply, map_sum]
  change (((K U F).d n (n + 1)) ≫ strictMonoCechComplexπ U F.obj t) (E.cochain n x) = _
  rw [strictMonoCechComplexFunctor_obj_d_comp_π, AddCommGrpCat.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  erw [map_zsmul, E.face t.val i ⟨_, x.property.1 _⟩]
  rw [zsmul_eval]
  exact congrArg ((-1 : ℤ) ^ i.val • ·) (congrArg (F.obj.map _)
    (E.cochain_π x ⟨t.val ∘ i.succAbove, t.property.comp (Fin.strictMono_succAbove i)⟩))

def underlying {k : ℕ} : closed f k →+ regularAlt f k where
  toFun z := ⟨z.val, z.property.1⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem cycle_exists {n : ℕ} (z : closed f (n + 1)) :
    ∃ y : (K U F).cycles n, ((K U F).iCycles n).hom y = E.cochain n (underlying z) := by
  apply HomologicalComplex.addCommGrpCat_exists_iCycles_eq _ (m := n + 1) (by simp)
  rw [E.cochain_diff, show diff f (underlying z) = 0 from Subtype.ext z.property.2, map_zero]

/-- The categorical cycle given by a closed chart array. -/
def cycle (n : ℕ) : closed f (n + 1) →+ (K U F).cycles n where
  toFun z := (E.cycle_exists z).choose
  map_zero' := by
    apply HomologicalComplex.addCommGrpCat_iCycles_injective
    rw [(E.cycle_exists _).choose_spec, map_zero, map_zero, map_zero]
  map_add' z w := by
    apply HomologicalComplex.addCommGrpCat_iCycles_injective
    rw [(E.cycle_exists _).choose_spec, map_add, map_add, map_add, (E.cycle_exists _).choose_spec,
      (E.cycle_exists _).choose_spec]

theorem cycle_apply {n : ℕ} (z : closed f (n + 1)) :
    ((K U F).iCycles n).hom (E.cycle n z) = E.cochain n (underlying z) :=
  (E.cycle_exists z).choose_spec

theorem cycle_surjective (n : ℕ) : Function.Surjective (E.cycle n) := by
  intro z
  obtain ⟨x, hx⟩ := (E.cochain_bijective n).2 (((K U F).iCycles n).hom z)
  have h : diff f x = 0 := by
    apply (E.cochain_bijective (n + 1)).1
    rw [← E.cochain_diff, hx, HomologicalComplex.addCommGrpCat_d_iCycles_apply, map_zero]
  refine ⟨⟨x.val, x.property, congrArg Subtype.val h⟩, ?_⟩
  apply HomologicalComplex.addCommGrpCat_iCycles_injective
  rw [cycle_apply]
  exact hx

def cls (n : ℕ) : closed f (n + 1) →+ (K U F).homology n :=
  ((K U F).homologyπ n).hom.comp (E.cycle n)

theorem cls_eq_zero {n : ℕ} (z : closed f (n + 2)) :
    E.cls (n + 1) z = 0 ↔ z ∈ LinearMap.range (coboundary f (n + 1)) := by
  refine (HomologicalComplex.addCommGrpCat_homologyπ_eq_zero_iff
    (K U F) (m := n) (by simp) (E.cycle (n + 1) z)).trans ?_
  rw [E.cycle_apply]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := (E.cochain_bijective n).2 y
    rw [E.cochain_diff] at hy
    exact ⟨x, Subtype.ext (congrArg (fun y : regularAlt f (n + 2) ↦ y.val)
      ((E.cochain_bijective (n + 1)).1 hy))⟩
  · rintro ⟨x, rfl⟩
    exact ⟨_, E.cochain_diff x⟩

def toOrdered (n : ℕ) : H f (n + 1) →+ (K U F).homology (n + 1) :=
  QuotientAddGroup.lift (LinearMap.range (coboundary f (n + 1))).toAddSubgroup (E.cls (n + 1))
    (fun z hz ↦ (E.cls_eq_zero z).mpr hz)

theorem toOrdered_mk {n : ℕ} (z : closed f (n + 2)) :
    E.toOrdered n (Submodule.Quotient.mk z) = E.cls (n + 1) z := rfl

theorem toOrdered_bijective (n : ℕ) : Function.Bijective (E.toOrdered n) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro z
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    rw [toOrdered_mk, cls_eq_zero, Submodule.Quotient.mk_eq_zero]
    exact id
  · intro z
    obtain ⟨y, rfl⟩ := HomologicalComplex.addCommGrpCat_homologyπ_surjective _ _ z
    obtain ⟨x, rfl⟩ := E.cycle_surjective _ y
    exact ⟨_, E.toOrdered_mk x⟩

/-- Restore the full Čech complex using signed extension, without
division by any factorial. -/
def cechEquiv (n : ℕ) : H f (n + 1) ≃+
    ((cechComplexFunctor U).obj F.obj).homology (n + 1) :=
  (AddEquiv.ofBijective _ (E.toOrdered_bijective n)).trans
    (asIso (HomologicalComplex.homologyMap
      ((toStrictMonoCechComplex U).app F.obj) (n + 1))).symm.addCommGroupIsoToAddEquiv

/-- The denominator-comparison module agrees with sheaf cohomology
in all positive degrees on an acyclic cover. Degree zero of `H` uses
the augmented complex, so is deliberately excluded. -/
def sheafEquiv (hU : ⨆ i, U i = ⊤)
    (hF : ∀ s : Finset α, s.Nonempty → ∀ k, Subsingleton (F.H' (k + 1) (s.inf U)))
    (n : ℕ) : H f (n + 1) ≃+ F.H (n + 1) :=
  (E.cechEquiv n).trans
    (TauCeti.Topology.homologyCechComplexIsoH U hU F hF (n + 1)).addCommGroupIsoToAddEquiv

end SectionsIso
end Comparison

end ScottishThirtyNine.Charts.Ordered
end
