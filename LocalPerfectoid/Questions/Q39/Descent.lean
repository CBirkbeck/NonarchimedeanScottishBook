module

public import LocalPerfectoid.Questions.Q39.Projections

/-! # Mayer–Vietoris at the stages of a surjective system -/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Continuity
open CategoryTheory TopologicalSpace Filter Inverse
open scoped Classical
universe u v
variable {X : TopCat.{u}} {ι : Type v} [Preorder ι]

namespace FiniteStage
variable (F : Ab X)

def res (q : ℕ) (U V : Opens X) : F.H' q V →+ F.H' q U :=
  if h : U ≤ V then Mayer.res F q h else 0

theorem res_eq (q : ℕ) {U V : Opens X} (h : U ≤ V) : res F q U V = Mayer.res F q h :=
  dite_eq_left h

def boundary (q : ℕ) (U V W Z : Opens X) : F.H' q W →+ F.H' (q + 1) Z :=
  (res F (q + 1) Z (U ⊔ V)).comp ((Mayer.boundary F q U V).comp (res F q (U ⊓ V) W))

theorem boundary_eq (q : ℕ) (U V : Opens X) (x : F.H' q (U ⊓ V)) :
    boundary F q U V (U ⊓ V) (U ⊔ V) x = Mayer.boundary F q U V x := by
  rw [boundary, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, res_eq F _ le_rfl,
    res_eq F _ le_rfl]
  have h (k : ℕ) (A : Opens X) (z : F.H' k A) : Mayer.res F k le_rfl z = z :=
    ConcreteCategory.congr_hom ((F.cohomologyPresheaf k).map_id (Opposite.op A)) z
  rw [h, h]

theorem separated {U V Z : Opens X} (hs : Z = U ⊔ V) (z : F.H' 0 Z)
    (hu : res F 0 U Z z = 0) (hv : res F 0 V Z z = 0) : z = 0 := by
  subst Z
  rw [res_eq F _ le_sup_left] at hu
  rw [res_eq F _ le_sup_right] at hv
  exact Continuity.separated F U V z hu hv

theorem glue (q : ℕ) {U V W Z : Opens X} (hi : W = U ⊓ V) (hs : Z = U ⊔ V)
    (x : F.H' q U) (y : F.H' q V) (h : res F q W U x = res F q W V y) :
    ∃ z : F.H' q Z, res F q U Z z = x ∧ res F q V Z z = y := by
  subst W Z
  rw [res_eq F _ inf_le_left, res_eq F _ inf_le_right] at h
  simp only [res_eq F q (le_sup_left : U ≤ U ⊔ V), res_eq F q (le_sup_right : V ≤ U ⊔ V)]
  exact Continuity.glue F q U V x y h

theorem inf (q : ℕ) {U V W Z : Opens X} (hi : W = U ⊓ V) (hs : Z = U ⊔ V) (z : F.H' q W) :
    boundary F q U V W Z z = 0 ↔
      ∃ (x : F.H' q U) (y : F.H' q V), res F q W U x - res F q W V y = z := by
  subst W Z
  simp only [boundary_eq, res_eq F q (inf_le_left : U ⊓ V ≤ U),
    res_eq F q (inf_le_right : U ⊓ V ≤ V)]
  exact Mayer.boundary_eq_zero_iff F q U V z

theorem sup (q : ℕ) {U V W Z : Opens X} (hi : W = U ⊓ V) (hs : Z = U ⊔ V)
    (z : F.H' (q + 1) Z) (hu : res F (q + 1) U Z z = 0) (hv : res F (q + 1) V Z z = 0) :
    ∃ x, boundary F q U V W Z x = z := by
  subst W Z
  rw [res_eq F _ le_sup_left] at hu
  rw [res_eq F _ le_sup_right] at hv
  simp only [boundary_eq]
  exact Mayer.exists_boundary F q U V z hu hv

variable {Y : TopCat.{u}} {G : Ab Y}
variable {F} (f : Y ⟶ X) (a : F ⟶ (push f).obj G)

theorem natural (q : ℕ) {U V : Opens X} {A B : Opens Y} (h : U ≤ V) (k : A ≤ B)
    (e : A ≤ (Opens.map f).obj U) (g : B ≤ (Opens.map f).obj V) (x : F.H' q V) :
    res G q A B (Inverse.pull f a q g x) = Inverse.pull f a q e (res F q U V x) := by
  rw [res_eq _ _ h, res_eq _ _ k, res_pull, pull_res]

theorem boundary_natural (q : ℕ) {U V W Z : Opens X} {A B C D : Opens Y}
    (hi : W = U ⊓ V) (hs : Z = U ⊔ V) (ki : C = A ⊓ B) (ks : D = A ⊔ B)
    (u : A ≤ (Opens.map f).obj U) (v : B ≤ (Opens.map f).obj V)
    (w : C ≤ (Opens.map f).obj W) (z : D ≤ (Opens.map f).obj Z)
    (x : F.H' q W) :
    boundary G q A B C D (Inverse.pull f a q w x) =
      Inverse.pull f a (q + 1) z (boundary F q U V W Z x) := by
  subst W Z C D
  rw [boundary_eq, boundary_eq]
  exact (pull_boundary f a q u v x).symm

end FiniteStage

namespace Coefficients

variable [QuasiSeparatedSpace X] {D : Projections X ι} (C : Coefficients D)
open FiniteStage

omit [QuasiSeparatedSpace X] in
theorem union {U V : CompactOpens X} {i : ι} (hu : Descends (D.p i) U.toOpens)
    (hv : Descends (D.p i) V.toOpens) : D.W (U ⊔ V) i = D.W U i ⊔ D.W V i :=
  stageOpen_sup (D.surj i) _ _ hu hv

theorem inter {U V : CompactOpens X} {i : ι} (hu : Descends (D.p i) U.toOpens)
    (hv : Descends (D.p i) V.toOpens) : D.W (U ⊓ V) i = D.W U i ⊓ D.W V i :=
  stageOpen_inf _ _ hu hv

def stages : Stages.{u, u, v} X ι where
  A := C.family
  res q {U V} _ i := FiniteStage.res (C.F i) q (D.W U i) (D.W V i)
  natural q {U V} h := by
    filter_upwards [D.opens U] with i hu
    intro j g x
    exact natural (D.t g) (C.a g) q (D.mono h hu) (D.mono h (D.later g hu))
      (D.tr g U) (D.tr g V) x
  refl q U := by
    apply Eventually.of_forall
    intro i z
    rw [res_eq _ _ le_rfl]
    exact ConcreteCategory.congr_hom ((C.F i).cohomologyPresheaf q |>.map_id
      (Opposite.op (D.W U i))) z
  trans q {U V W} h g := by
    filter_upwards [D.opens U, D.opens V] with i hu hv
    intro x
    rw [res_eq _ _ (D.mono h hu), res_eq _ _ (D.mono g hv),
      res_eq _ _ (D.mono (h.trans g) hu)]
    exact Mayer.res_comp ..
  bot q := by
    apply Eventually.of_forall
    intro i
    change ∀ x : (C.F i).H' q (stageOpen (D.p i) ⊥), x = 0
    rw [stageOpen_bot (D.surj i)]
    exact Mayer.bottom q
  separated U V := by
    filter_upwards [D.opens U, D.opens V] with i hu hv
    exact FiniteStage.separated (C.F i) (union (D := D) hu hv)
  glue q U V := by
    filter_upwards [D.opens U, D.opens V] with i hu hv
    exact FiniteStage.glue (C.F i) q (inter (D := D) hu hv) (union (D := D) hu hv)
  δ q U V i := boundary (C.F i) q (D.W U i) (D.W V i) (D.W (U ⊓ V) i) (D.W (U ⊔ V) i)
  δ_natural q U V := by
    filter_upwards [D.opens U, D.opens V] with i hu hv
    intro j g x
    exact boundary_natural (D.t g) (C.a g) q (inter (D := D) hu hv) (union (D := D) hu hv)
      (inter (D := D) (D.later g hu) (D.later g hv))
      (union (D := D) (D.later g hu) (D.later g hv))
      (D.tr g U) (D.tr g V) (D.tr g _) (D.tr g _) x
  exact_inf q U V := by
    filter_upwards [D.opens U, D.opens V] with i hu hv
    exact FiniteStage.inf (C.F i) q (inter (D := D) hu hv) (union (D := D) hu hv)
  exact_sup q U V := by
    filter_upwards [D.opens U, D.opens V] with i hu hv
    exact FiniteStage.sup (C.F i) q (inter (D := D) hu hv) (union (D := D) hu hv)

variable {G : Ab X} (b : ∀ i, C.F i ⟶ (push (D.p i)).obj G)

def cocone (hb : ∀ {i j} (e : i ≤ j), HEq (compose _ _ (C.a e) (b j)) (b i)) :
    C.stages.Cocone (sheafSystem G) where
  map q W i := Inverse.pull _ (b i) q (D.cone i W)
  compatible q W i j g x := pull_comp_of_eq _ _ (C.a g) (b j) (D.factor g)
    (hb g) q (D.tr g W) (D.cone j W) (D.cone i W) x
  natural q {U V} h := by
    filter_upwards [D.opens U] with i hu
    intro x
    exact (congrArg (Inverse.pull _ (b i) q (D.cone i U))
      (DFunLike.congr_fun (res_eq (C.F i) q (D.mono h hu)) x)).trans
      (pull_square _ (b i) q (D.cone i V) (D.cone i U) (D.mono h hu) h x).symm
  boundary q U V := by
    filter_upwards [D.opens U, D.opens V] with i hu hv
    intro x
    have hz := boundary_natural (D.p i) (b i) q (inter (D := D) hu hv)
      (union (D := D) hu hv) rfl rfl (D.cone i U) (D.cone i V)
      (D.cone i (U ⊓ V)) (D.cone i (U ⊔ V)) x
    rw [boundary_eq] at hz
    exact hz.symm

end Coefficients
end ScottishThirtyNine.Continuity
end
