module

public import LocalPerfectoid.Questions.Q18.TestModel

/-! # Representing sections above a finite étale surjection -/

@[expose] public section
noncomputable section

namespace ScottishEighteen.Affinoid.Site

open CategoryTheory Opposite TauCeti TauCeti.Huber TauCeti.AdicSpace
open TauCeti.ValuationSpectrum TopologicalSpace Patch
open Chart (Hom Open map morphism point_map map_comp)
open scoped TensorProduct

variable {R : Type} [CommRing R] [UniformSpace R] [IsTopologicalRing R]
    [IsTateRing R] [IsStablyUniform R] {S : Pair R}
    {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [IsTateRing A] [CompleteSpace A] [T2Space A] [IsStablyUniform A] {T : Pair A}
    {P : (Etale S)ᵒᵖ ⥤ Type}

def Above {Y : Etale S} (X : Etale S) (P : (Etale S)ᵒᵖ ⥤ Type) (z : P.obj (op Y)) :=
  ∀ ⦃Z : Etale S⦄ (_ : Z ⟶ X) (w : P.obj (op Z)), ∃! t : Z ⟶ Y, P.map t.op z = w

omit [IsUniformAddGroup A] [CompleteSpace A] [T2Space A] in
theorem above {X Y W : Etale S} {i : W ⟶ X} {j : W ⟶ Y}
    {f : space X ⟶ overBase T} {g : space Y ⟶ overBase T} {r : overBase T ⟶ overBase S}
    [PreAdicSpace.IsOpenImmersion r.hom] (hf : f ≫ r = X.obj.hom)
    (hg : g ≫ r = Y.obj.hom) (sq : IsPullback (adic i) (adic j) f g)
    {z : P.obj (op Y)} (hu : Universal i P (P.map j.op z)) : Above X P z := by
  have : Mono r := by
    constructor
    intro Z a b e
    exact InducedCategory.hom_ext ((cancel_mono r.hom).mp (congrArg (fun j ↦ j.hom) e))
  intro Z k w
  obtain ⟨a, ⟨ha, ha'⟩, hu'⟩ := hu k w
  refine ⟨a ≫ j, by dsimp only; rw [op_comp, P.map_comp, types_comp_apply, ha'], ?_⟩
  intro t ht
  have e : adic k ≫ f = adic t ≫ g := by
    rw [← cancel_mono r, Category.assoc, Category.assoc, hf, hg]
    exact (Over.w k.hom).trans (Over.w t.hom).symm
  let l := sq.lift (adic k) (adic t) e
  have h₁ : l ≫ adic i = adic k := sq.lift_fst _ _ _
  have h₂ : l ≫ adic j = adic t := sq.lift_snd _ _ _
  have hl : l ≫ W.obj.hom = Z.obj.hom := by
    rw [← Over.w i.hom, ← Category.assoc, h₁]
    exact Over.w k.hom
  let b : Z ⟶ W := over l hl
  have hb : b ≫ j = t := ext h₂
  rw [← hb, op_comp, P.map_comp, types_comp_apply] at ht
  exact hb.symm.trans (congrArg (· ≫ j) (hu' _ ⟨ext h₁, ht⟩))

attribute [local instance] Affinoid.topology Affinoid.module Affinoid.uniformGroup
  Affinoid.topRing Affinoid.tate Affinoid.comp Affinoid.t2 Affinoid.stable

variable (r : overBase T ⟶ overBase S) [PreAdicSpace.IsOpenImmersion r.hom]

theorem over_tensor {B C D : CommAlgCat.FiniteEtale.{0} A} (u : B ⟶ C) (v : D ⟶ C)
    [Algebra B.obj C.obj] (hu : u.hom.hom.toRingHom = algebraMap B.obj C.obj)
    (e : B.obj ⊗[A] D.obj ≃ₐ[B.obj] C.obj) (he : ∀ d, e (1 ⊗ₜ d) = v.hom.hom d) :
    IsPullback (adic ((probe r).map u.op)) (adic ((probe r).map v.op))
      (Affinoid.adic T B).hom (Affinoid.adic T D).hom := by
  have hi : (lift T u).toRingHom = algebraMap B.obj C.obj := by
    rw [lift, Pair.finiteAlgebra.lift_toRingHom, hu]
  have h := recover (Pair.finiteAlgebra.algebraHom_toRingHom T B.obj)
    (Pair.finiteAlgebra.algebraHom_toRingHom T D.obj) hi (lift_etale T u)
    ((lift_comp T u).trans (lift_comp T v).symm) e (fun d ↦ by
      rw [lift, Pair.finiteAlgebra.lift_toRingHom]; exact he d)
  exact isPullback_ofPair_of_isCompletedPushout
    (isSheafyForEveryPresentation_of_isStablyUniform T.isRingOfIntegralElements)
    (sheafy T B) (sheafy T D) (sheafy T C) h

theorem ff {B : CommAlgCat.FiniteEtale.{0} A}
    (h : Function.Surjective (Affinoid.adic T B).hom.hom.base) :
    Module.FaithfullyFlat A B.obj := by
  have hq : Function.Surjective (baseMap T B).spaComap := by
    intro x
    let p := (std T).point.symm x
    obtain ⟨y, hy⟩ := h p
    exact ⟨(chart T B).point y, ((point_map (A := std T) (B := chart T B)
      (baseMap T B) y).symm.trans (congrArg (std T).point hy)).trans
      ((std T).point.apply_symm_apply x)⟩
  have hff := (Pair.finiteAlgebra.isFiniteEtale_algebraHom T B.obj).surjective_spaComap_iff.mp hq
  rwa [Pair.finiteAlgebra.algebraHom_toRingHom, RingHom.faithfullyFlat_algebraMap_iff] at hff

theorem above_standard {B C : CommAlgCat.FiniteEtale.{0} A} {u : B ⟶ C}
    (h : Presieve.IsSheaf (etaleSite S) P)
    (hs : Function.Surjective (Affinoid.adic T B).hom.hom.base)
    {x : P.obj (op ((probe r).obj (op C)))} (hx : Universal ((probe r).map u.op) P x) :
    ∃ (D : CommAlgCat.FiniteEtale.{0} A) (z : P.obj (op ((probe r).obj (op D)))),
      Above ((probe r).obj (op B)) P z := by
  let _ := u.hom.hom.toRingHom.toAlgebra
  have : IsScalarTower A B.obj C.obj :=
    IsScalarTower.of_algebraMap_eq' u.hom.hom.comp_algebraMap.symm
  have : Algebra.Etale B.obj C.obj := Algebra.Etale.of_restrictScalars A B.obj C.obj
  have : Module.Finite B.obj C.obj := Module.Finite.of_restrictScalars_finite A B.obj C.obj
  have := ff hs
  have hr : Effective.Represents (testAlgebras r P) B.obj (B := C.obj) x :=
    represents r (B := B) (C := C) (P := P) (x := x) (u := u)
      (show u.hom.hom.toRingHom = algebraMap B.obj C.obj from rfl) hx
  obtain ⟨D, _, _, _, _, z, i, e, he, hi, -⟩ := Effective.effective (testAlgebras r P)
    (B := C.obj) (S := B.obj) (x := x) hr (descent_algebras r h)
  let J : CommAlgCat.FiniteEtale A := ⟨CommAlgCat.of A D, inferInstance, inferInstance⟩
  let v : J ⟶ C := ObjectProperty.homMk (CommAlgCat.ofHom i)
  refine ⟨J, z, above (r := r) (P := P) rfl rfl (over_tensor r u v rfl e hi) ?_⟩
  exact (show P.map ((probe r).map v.op).op z = x from he).symm ▸ hx

end ScottishEighteen.Affinoid.Site
end
