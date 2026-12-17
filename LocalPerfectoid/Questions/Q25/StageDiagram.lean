module

public import LocalPerfectoid.Questions.Q25.StageOpens

/-! # A small colimit of finite-stage affinoid rings -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace
open ScottishBook.Question26 Model Local ScottishTwentyOne.Tilde

set_option maxHeartbeats 1500000

variable {X Y Z : PreAdicSpace.{0}} {F : X ⟶ X} (T : PathCone F Y) (w : Z ⟶ Y)

open CategoryTheory.Limits

def stageDiagram : StageOpen T w ⥤ CommRingCat.{0} where
  obj a := CommRingCat.of (SpaceSections a.chart.A)
  map u := CommRingCat.ofHom (StageOpen.restriction (leOfHom u)).appTop
  map_id a := by
    change CommRingCat.ofHom (StageOpen.restriction (le_refl a)).appTop = 𝟙 _
    rw [StageOpen.restriction_refl,PreAdicSpace.Hom.appTop_id]
    rfl
  map_comp {a b c} u v := by
    change CommRingCat.ofHom (StageOpen.restriction ((leOfHom u).trans (leOfHom v))).appTop = _
    rw [StageOpen.restriction_trans,PreAdicSpace.Hom.appTop_comp,CommRingCat.ofHom_comp]

def stageCocone : Cocone (stageDiagram T w) where
  pt := CommRingCat.of (SpaceSections Z)
  ι := {
    app a := CommRingCat.ofHom a.factor.appTop
    naturality {a b} f := by
      erw [Functor.const_obj_map, Category.comp_id]
      change CommRingCat.ofHom (StageOpen.restriction (leOfHom f)).appTop ≫
        CommRingCat.ofHom b.factor.appTop = CommRingCat.ofHom a.factor.appTop
      rw [← CommRingCat.ofHom_comp,← PreAdicSpace.Hom.appTop_comp,StageOpen.factor_restrict] }

/-- The canonical map from the ring colimit of the affinoid factorizations. -/
def stageColimitMap : ↥(colimit (stageDiagram T w)) →+* SpaceSections Z :=
  (colimit.desc (stageDiagram T w) (stageCocone T w)).hom

theorem factor_images :
    (⋃ a : StageOpen T w, Set.range a.factor.appTop) =
      ⋃ i, affinoidImages (w ≫ T.level i) := by
  apply Set.Subset.antisymm
  · refine Set.iUnion_subset fun a x hx ↦ ?_
    exact Set.mem_iUnion.mpr ⟨a.i,a.chart,a.factor,a.factor_chart,hx⟩
  refine Set.iUnion_subset fun i ↦ ?_
  rintro _ ⟨b,g,hg,x,rfl⟩
  let a : StageOpen T w := ⟨i,b.U,⟨b,rfl⟩,by
    rw [← hg]
    rintro _ ⟨z,rfl⟩
    exact ⟨g.base z,rfl⟩⟩
  let u := IsOpenImmersion.lift b.j a.chart.j a.range_chart.le
  have hu : a.factor ≫ u = g := by
    apply (cancel_mono b.j).mp
    rw [Category.assoc,show u ≫ b.j = a.chart.j from IsOpenImmersion.lift_fac _ _ _,
      a.factor_chart,hg]
  refine Set.mem_iUnion.mpr ⟨a,u.appTop x,?_⟩
  change (a.factor.appTop.comp u.appTop) x = _
  rw [← PreAdicSpace.Hom.appTop_comp,hu]

end ScottishTwentyFive.Eventual.Rigid
end
