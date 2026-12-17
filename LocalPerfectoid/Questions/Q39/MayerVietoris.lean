module

public import Mathlib.Topology.Sheaves.AddCommGrpCat
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.Topology.Sheaves.MayerVietoris
public import TauCeti.CategoryTheory.Sites.SheafCohomology.MayerVietoris
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Terminal
import TauCeti.Algebra.Homology.Ext.Efface
import Mathlib.Topology.Sheaves.LocallySurjective
import Mathlib.Algebra.Homology.ShortComplex.Ab

/-!
# Mayer-Vietoris induction for elementwise torsion

We work with the ordinary derived sheaf cohomology of an arbitrary
topological space. A positive-degree class dies on some neighbourhood
of each point. With binary refinements and a section-level estimate on
the difference map, we propagate this local vanishing up each tree.
At the internal vertices the Mayer-Vietoris boundary brings in a class
one degree lower. The exponents need only be chosen per class.
-/

@[expose] public section
noncomputable section

namespace ScottishThirtyNine.Mayer

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian TopologicalSpace Opposite
open TauCeti.CategoryTheory

universe u
variable {X : Type u} [TopologicalSpace X]

variable (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})

/-- Every class of positive degree vanishes locally. Efface the Ext class
using an epimorphism to the free abelian sheaf on the open, and lift the
universal section locally through the epimorphism. -/
theorem local_zero (k : ℕ) {U : Opens X} (z : F.H' (k + 1) U) (x : X) (hx : x ∈ U) :
    ∃ (V : Opens X) (h : V ≤ U), x ∈ V ∧
      (F.cohomologyPresheaf (k + 1)).map (homOfLE h).op z = 0 := by
  let W := (freeYonedaSheafFunctor (Opens.grothendieckTopology X)).obj U
  let s := freeYonedaSheafSectionsEquiv (Opens.grothendieckTopology X) U W (𝟙 _)
  obtain ⟨Z, g, hg, hz⟩ := Ext.exists_epi_mk₀_comp_eq_zero (F.H'AddEquivExt (k + 1) U z)
  have hsur := (TopCat.Sheaf.isLocallySurjective_iff_epi (X := TopCat.of X) g).mpr hg
  obtain ⟨V, i, ⟨t, ht⟩, hV⟩ := hsur.imageSieve_mem s x hx
  let f := (freeYonedaSheafSectionsEquiv (Opens.grothendieckTopology X) V Z).symm t
  have e : (freeYonedaSheafFunctor (Opens.grothendieckTopology X)).map i = f ≫ g := by
    apply (freeYonedaSheafSectionsEquiv (Opens.grothendieckTopology X) V W).injective
    rw [freeYonedaSheafSectionsEquiv_naturality_right]
    unfold f
    rw [AddEquiv.apply_symm_apply, ht]
    simpa only [Category.comp_id] using
      freeYonedaSheafSectionsEquiv_naturality_left (Opens.grothendieckTopology X) i W (𝟙 _)
  refine ⟨V, leOfHom i, hV, ?_⟩
  change (Ext.mk₀ ((freeYonedaSheafFunctor (Opens.grothendieckTopology X)).map i)).comp
    (F.H'AddEquivExt (k + 1) U z)
    (zero_add _) = 0
  rw [e, ← Ext.mk₀_comp_mk₀_assoc, hz, Ext.comp_zero]

/-- Restriction on ordinary sheaf cohomology over an open subset. -/
abbrev res (k : ℕ) {U V : Opens X} (h : U ≤ V) : F.H' k V →+ F.H' k U :=
  ((F.cohomologyPresheaf k).map (homOfLE h).op).hom

abbrev boundary (k : ℕ) (U V : Opens X) : F.H' k (U ⊓ V) →+ F.H' (k + 1) (U ⊔ V) :=
  ((Opens.mayerVietorisSquare U V).δ F k (k + 1) rfl).hom

/-- A class which restricts to zero on the two opens is a Mayer-Vietoris
boundary from the intersection. -/
theorem exists_boundary (k : ℕ) (U V : Opens X) (z : F.H' (k + 1) (U ⊔ V))
    (hu : res F (k + 1) (le_sup_left : U ≤ U ⊔ V) z = 0)
    (hv : res F (k + 1) (le_sup_right : V ≤ U ⊔ V) z = 0) :
    ∃ x, boundary F k U V x = z := by
  let S := Opens.mayerVietorisSquare U V
  have he := (ShortComplex.ab_exact_iff_function_exact _).mp
    ((S.sequence_exact F k (k + 1) rfl).exact 2)
  refine (he z).mp ?_
  change S.toBiprod F _ z = 0
  refine (S.toBiprod_apply F z).trans ?_
  change (AddCommGrpCat.biprodIsoProd (F.H' (k + 1) U) (F.H' (k + 1) V)).inv
    (res F _ le_sup_left z, res F _ le_sup_right z) = 0
  rw [hu, hv]
  exact map_zero _

theorem boundary_diff (k : ℕ) (U V : Opens X) (x : F.H' k U) (y : F.H' k V) :
    boundary F k U V (res F k inf_le_left x - res F k inf_le_right y) = 0 := by
  let S := Opens.mayerVietorisSquare U V
  let z := (AddCommGrpCat.biprodIsoProd (F.H' k U) (F.H' k V)).inv (x, y)
  have he := (ShortComplex.ab_exact_iff_function_exact _).mp
    ((S.sequence_exact F k (k + 1) rfl).exact 1)
  have h : S.δ F k (k + 1) rfl (S.fromBiprod F k z) = 0 := he.apply_apply_eq_zero z
  rw [show S.fromBiprod F k z = _ from S.fromBiprod_biprodIsoProd_inv_apply F x y] at h
  exact h

/-- Exactness at the intersection, including in degree zero. -/
theorem boundary_eq_zero_iff (k : ℕ) (U V : Opens X) (z : F.H' k (U ⊓ V)) :
    boundary F k U V z = 0 ↔ ∃ (x : F.H' k U) (y : F.H' k V),
      res F k inf_le_left x - res F k inf_le_right y = z := by
  constructor
  · intro h
    let S := Opens.mayerVietorisSquare U V
    have he := (ShortComplex.ab_exact_iff_function_exact _).mp
      ((S.sequence_exact F k (k + 1) rfl).exact 1)
    obtain ⟨a, ha⟩ := (he z).mp h
    obtain ⟨⟨x, y⟩, rfl⟩ := (ConcreteCategory.bijective_of_isIso
      (AddCommGrpCat.biprodIsoProd (F.H' k S.X₂) (F.H' k S.X₃)).inv).2 a
    exact ⟨x, y, (S.fromBiprod_biprodIsoProd_inv_apply F x y).symm.trans ha⟩
  · rintro ⟨x, y, rfl⟩
    exact boundary_diff F k U V x y

theorem res_comp (k : ℕ) {W U V : Opens X} (h : W ≤ U) (g : U ≤ V) (z : F.H' k V) :
    res F k h (res F k g z) = res F k (h.trans g) z := by
  exact ConcreteCategory.congr_hom
    ((F.cohomologyPresheaf k).map_comp (homOfLE g).op (homOfLE h).op).symm z

variable {F} (s : F ⟶ F)

/-- Action of a coefficient endomorphism in sheaf cohomology. -/
abbrev act (k : ℕ) (W : Opens X) : F.H' k W →+ F.H' k W :=
  (((Sheaf.cohomologyPresheafFunctor (Opens.grothendieckTopology X) k).map s).app (op W)).hom

theorem res_act (k n : ℕ) {U V : Opens X} (h : U ≤ V) (z : F.H' k V) :
    res F k h ((act s k V)^[n] z) = (act s k U)^[n] (res F k h z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    let e := (Sheaf.cohomologyPresheafFunctor (Opens.grothendieckTopology X) k).map s
    exact ConcreteCategory.congr_hom (e.naturality (homOfLE h).op).symm _

theorem act_boundary (k n : ℕ) (U V : Opens X) (x : F.H' k (U ⊓ V)) :
    (act s (k + 1) (U ⊔ V))^[n] (boundary F k U V x) =
      boundary F k U V ((act s k (U ⊓ V))^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact ConcreteCategory.congr_hom
      ((Opens.mayerVietorisSquare U V).δ_naturality_right F s k (k + 1) rfl) _

theorem zero_act (n : ℕ) (W : Opens X) (x : F.H' 0 W) :
    cohomologyZeroSectionsEquiv F W ((act s 0 W)^[n] x) =
      (s.hom.app (op W))^[n] (cohomologyZeroSectionsEquiv F W x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    exact cohomologyZeroSectionsEquiv_naturality_right s W _

/-- The analytic condition on a binary cut. The exponent may depend on
the section on the intersection. -/
def SplitSections (U V : Opens X) : Prop :=
  ∀ z : F.obj.obj (op (U ⊓ V)), ∃ (n : ℕ) (x : F.obj.obj (op U)) (y : F.obj.obj (op V)),
    (s.hom.app (op (U ⊓ V)))^[n] z =
      F.obj.map (homOfLE inf_le_left).op x - F.obj.map (homOfLE inf_le_right).op y

theorem kills_boundary_zero {U V : Opens X} (h : SplitSections s U V) (z : F.H' 0 (U ⊓ V)) :
    ∃ n : ℕ, (act s 1 (U ⊔ V))^[n] (boundary F 0 U V z) = 0 := by
  obtain ⟨n, x, y, he⟩ := h (cohomologyZeroSectionsEquiv F _ z)
  obtain ⟨a, rfl⟩ := (cohomologyZeroSectionsEquiv F U).surjective x
  obtain ⟨b, rfl⟩ := (cohomologyZeroSectionsEquiv F V).surjective y
  have hx : (act s 0 (U ⊓ V))^[n] z = res F 0 inf_le_left a - res F 0 inf_le_right b := by
    apply (cohomologyZeroSectionsEquiv F (U ⊓ V)).injective
    rw [zero_act, he, map_sub]
    exact congrArg₂ (· - ·)
      (cohomologyZeroSectionsEquiv_naturality_left F (homOfLE inf_le_left) a).symm
      (cohomologyZeroSectionsEquiv_naturality_left F (homOfLE inf_le_right) b).symm
  exact ⟨n, by rw [act_boundary, hx, boundary_diff]⟩

/-- Torsion for the coefficient action on a single cohomology class. -/
def Killed (k : ℕ) (U : Opens X) (z : F.H' k U) := ∃ n : ℕ, (act s k U)^[n] z = 0

theorem Killed.of_zero {k : ℕ} {U : Opens X} {z : F.H' k U} (h : z = 0) :
    Killed s k U z := ⟨0, h⟩

theorem bottom (k : ℕ) (z : F.H' k ⊥) : z = 0 := by
  let A := (freeYonedaSheafFunctor (Opens.grothendieckTopology X)).obj ⊥
  have h : IsZero A := isZero_freeYonedaSheaf_of_bot_mem (Opens.grothendieckTopology X)
    (fun _ hx ↦ False.elim hx)
  apply (F.H'AddEquivExt k ⊥).injective
  rw [map_zero]
  let y : Ext A F k := F.H'AddEquivExt k ⊥ z
  change y = 0
  calc
    y = (Ext.mk₀ (𝟙 A)).comp y (zero_add k) := (Ext.mk₀_id_comp y).symm
    _ = 0 := by rw [h.eq_of_src (𝟙 A) 0, Ext.mk₀_zero, Ext.zero_comp]

private theorem iterate_zero {G : Type*} [AddCommGroup G] (a : G →+ G) (n : ℕ) :
    a^[n] 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, map_zero]

/-- Propagation across one binary cover. No common exponent for
classes on either half is needed. -/
theorem killed_union {k : ℕ} (U V : Opens X) (z : F.H' (k + 1) (U ⊔ V))
    (hu : Killed s (k + 1) U (res F (k + 1) le_sup_left z))
    (hv : Killed s (k + 1) V (res F (k + 1) le_sup_right z))
    (hb : ∀ x, Killed s (k + 1) (U ⊔ V) (boundary F k U V x)) :
    Killed s (k + 1) (U ⊔ V) z := by
  obtain ⟨m, hm⟩ := hu
  obtain ⟨n, hn⟩ := hv
  obtain ⟨x, hx⟩ := exists_boundary F k U V ((act s (k + 1) (U ⊔ V))^[m + n] z)
    (by rw [res_act, Nat.add_comm m n, Function.iterate_add_apply, hm, iterate_zero])
    (by rw [res_act, Function.iterate_add_apply, hn, iterate_zero])
  obtain ⟨l, hl⟩ := hb x
  exact ⟨l + (m + n), by rw [Function.iterate_add_apply, ← hx, hl]⟩

/-- A binary refinement principle. At a leaf the open lies in a specified
neighbourhood. At an internal vertex the two opens form an allowed cut,
and their intersection is a basic open. -/
def Refines (basic : Opens X → Prop) (cut : Opens X → Opens X → Prop) :=
  ∀ W, basic W → ∀ P : Opens X → Prop, P ⊥ →
    (∀ x ∈ W, ∃ U : Opens X, x ∈ U ∧ ∀ Y ≤ U, P Y) →
    (∀ U V, cut U V → basic (U ⊓ V) → P U → P V → P (U ⊔ V)) → P W

variable {basic : Opens X → Prop} {cut : Opens X → Opens X → Prop}

/-- On a basis admitting binary refinements, splitting differences in
degree zero up to powers implies elementwise torsion in all positive
degrees of ordinary sheaf cohomology. -/
theorem torsion_on (h : Refines basic cut) (hc : ∀ U V, cut U V → SplitSections s U V)
    (k : ℕ) (W : Opens X) (hw : basic W) (z : F.H' (k + 1) W) : Killed s (k + 1) W z := by
  suffices step : ∀ j : ℕ, (∀ U V, cut U V → basic (U ⊓ V) →
      ∀ y, Killed s (j + 1) (U ⊔ V) (boundary F j U V y)) →
      ∀ A, basic A → ∀ y, Killed s (j + 1) A y by
    induction k generalizing W with
    | zero => exact step 0 (fun U V hu _ ↦ kills_boundary_zero s (hc U V hu)) W hw z
    | succ k ih =>
      refine step (k + 1) (fun U V _ hm y ↦ ?_) W hw z
      obtain ⟨n, hn⟩ := ih (U ⊓ V) hm y
      exact ⟨n, by rw [act_boundary, hn, map_zero]⟩
  intro j hb A ha y
  let P (B : Opens X) := ∀ e : B ≤ A, Killed s (j + 1) B (res F (j + 1) e y)
  have hp : P A := by
    apply h A ha P (fun _ ↦ Killed.of_zero s (bottom _ _))
    · intro x hx
      obtain ⟨U, e, hU, he⟩ := local_zero F j y x hx
      refine ⟨U, hU, fun Y hy _ ↦ Killed.of_zero s ?_⟩
      have he' : res F (j + 1) e y = 0 := he
      rw [← res_comp F _ hy e, he', map_zero]
    · intro U V hu hm hl hr e
      refine killed_union s U V _ ?_ ?_ (hb U V hu hm)
      · rw [res_comp]; exact hl _
      · rw [res_comp]; exact hr _
  have e : res F (j + 1) (le_refl A) y = y :=
    ConcreteCategory.congr_hom ((F.cohomologyPresheaf (j + 1)).map_id (op A)) y
  simpa only [e] using hp le_rfl

/-- Global form for the ordinary cohomology groups of a sheaf. -/
theorem torsion (h : Refines basic cut) (hc : ∀ U V, cut U V → SplitSections s U V)
    (hX : basic ⊤) (k : ℕ) (z : F.H (k + 1)) :
    ∃ n : ℕ, (Sheaf.H.map s (k + 1))^[n] z = 0 := by
  let e := Sheaf.cohomologyPresheafEvaluationIsoFunctorH (Opens.grothendieckTopology X)
    (k + 1) isTerminalTop
  let g : F.H' (k + 1) ⊤ →+ F.H (k + 1) := (e.hom.app F).hom
  have hg : Function.Surjective g := (ConcreteCategory.bijective_of_isIso (e.hom.app F)).2
  obtain ⟨x, rfl⟩ := hg z
  obtain ⟨n, hn⟩ := torsion_on s h hc k ⊤ hX x
  have he (m : ℕ) : (Sheaf.H.map s (k + 1))^[m] (g x) =
      g ((act s (k + 1) ⊤)^[m] x) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact ConcreteCategory.congr_hom (e.hom.naturality s).symm _
  exact ⟨n, (he n).trans (by rw [hn, map_zero])⟩

end ScottishThirtyNine.Mayer
end
