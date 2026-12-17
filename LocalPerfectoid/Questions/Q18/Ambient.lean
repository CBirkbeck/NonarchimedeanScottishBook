module

public import LocalPerfectoid.Questions.Q18.PullChart

/-! # Pullbacks of finite étale covers in the category of adic spaces -/

@[expose] public section
noncomputable section

namespace ScottishEighteen.Affinoid

open TauCeti TauCeti.Huber TauCeti.AdicSpace CategoryTheory
open Patch

variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [IsTateRing A] [CompleteSpace A] [T2Space A] [IsStablyUniform A]
    (S : Pair A)

attribute [local instance] Affinoid.topology Affinoid.module Affinoid.uniformGroup
  Affinoid.topRing Affinoid.tate Affinoid.comp Affinoid.t2 Affinoid.stable

abbrev chart (B : CommAlgCat.FiniteEtale.{0} A) : Chart := ⟨_, pair S B, sheafy S B⟩

theorem standard_pull {B C D : CommAlgCat.FiniteEtale.{0} A} (f : B ⟶ C) (g : B ⟶ D) :
    ∃ (W : AdicSpace.{0}) (a : W ⟶ (adic S C).left) (b : W ⟶ (adic S D).left),
      IsPullback a b (adicMap S f).left (adicMap S g).left ∧
      AdicSpace.IsFiniteEtale (a ≫ (adic S C).hom) := by
  obtain ⟨W, i, j, hi, hp⟩ := Chart.pull (S := chart S B) (T := chart S C) (U := chart S D)
    (lift S f) (lift S g) (lift_etale S g)
  refine ⟨W.XSpace, Chart.morphism i, Chart.morphism j, hp, ?_⟩
  let hS := isSheafyForEveryPresentation_of_isStablyUniform S.isRingOfIntegralElements
  change AdicSpace.IsFiniteEtale
    (comapOfPair (sheafy S C) W.sheaf i ≫ comapOfPair hS (sheafy S C) (baseMap S C))
  rw [← comapOfPair_comp]
  exact isFiniteEtale_comapOfPair _ _ _ (hi.comp (Pair.finiteAlgebra.isFiniteEtale_algebraHom _ _))

abbrev source : Covers S ⥤ AdicSpace.{0} :=
  (realize S).essImage.ι ⋙ Over.forget _

/-- The full category of finite étale adic covers admits pullbacks which
remain pullbacks in the ambient adic category. -/
theorem ambient_square {X Y Z : Covers S} (f : X ⟶ Z) (g : Y ⟶ Z) :
    ∃ (W : Covers S) (p : W ⟶ X) (q : W ⟶ Y), p ≫ f = q ≫ g ∧
      IsPullback p.hom.left q.hom.left f.hom.left g.hom.left := by
  let E := equivalence S
  let d := Functor.isoWhiskerRight E.counitIso (source S)
  obtain ⟨U, a, b, h, hfin⟩ := standard_pull S (E.inverse.map f).unop (E.inverse.map g).unop
  let i : U ⟶ X.obj.left := a ≫ (d.app X).hom
  let j : U ⟶ Y.obj.left := b ≫ (d.app Y).hom
  have hp : IsPullback i j f.hom.left g.hom.left := by
    refine h.of_iso (Iso.refl _) (d.app X) (d.app Y) (d.app Z) ?_ ?_ ?_ ?_
    · rw [Iso.refl_hom, Category.id_comp]
    · rw [Iso.refl_hom, Category.id_comp]
    · exact d.hom.naturality f
    · exact d.hom.naturality g
  have he : i ≫ X.obj.hom = a ≫ (adic S (E.inverse.obj X).unop).hom := by
    exact (Category.assoc a (d.app X).hom X.obj.hom).trans
      (congrArg (fun t ↦ a ≫ t) (Over.w (E.counitIso.hom.app X).hom))
  let W : Covers S := ⟨Over.mk (i ≫ X.obj.hom), (covers_iff S _).mpr (by
    change AdicSpace.IsFiniteEtale (i ≫ X.obj.hom)
    rw [he]; exact hfin)⟩
  have hj : j ≫ Y.obj.hom = i ≫ X.obj.hom := by
    rw [← Over.w f.hom, ← Over.w g.hom, ← Category.assoc, ← Category.assoc, hp.w]
  let p : W ⟶ X := ObjectProperty.homMk (Over.homMk i rfl)
  let q : W ⟶ Y := ObjectProperty.homMk (Over.homMk j hj)
  exact ⟨W, p, q, InducedCategory.hom_ext (Over.OverMorphism.ext hp.w), hp⟩

end ScottishEighteen.Affinoid
end
