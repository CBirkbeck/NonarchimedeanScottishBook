module
public import LocalPerfectoid.Questions.Q25.Unique
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.GlueMorphisms

/-! # Morphisms into tilde-limits are determined by their projections -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace Opposite
open ScottishBook.Question26 Model Local ScottishTwentyOne.Tilde

variable {X Y Z : PreAdicSpace.{0}}

variable {F : X ⟶ X} (T : PathCone F Y)

/-- Morphisms into a tilde-limit agree if they do so at each stage.
The source need only be sheafy. -/
theorem TildeCover.unique (hd : TildeCover T) (hZ : isSheafy Z)
    {f g : Z ⟶ Y} (h : ∀ n, f ≫ T.level n = g ≫ T.level n) : f = g := by
  have he (z : Z) : f.base z = g.base z := by
    apply T.points.injective
    apply Subtype.ext
    funext n
    rw [T.at_level, T.at_level]
    exact congrArg (fun k ↦ k.base z) (h n)
  apply hom_ext_of_forall_exists_isOpenImmersion hZ
  intro z
  obtain ⟨B, _, _, _, _, _, _, _, S, hS, Q, hQ, w, hw, hy, hD⟩ := hd (f.base z)
  let O : Opens Y := ⟨Set.range w.base, w.isOpenEmbedding.isOpenMap.isOpen_range⟩
  let U := (Opens.map f.base).obj O
  let i := Z.ofRestrict U.isOpenEmbedding
  have hi (x : Z.restrict U.isOpenEmbedding) : i.base x = x.val := rfl
  have hf : Set.range (i ≫ f).base ⊆ Set.range w.base := by
    rintro _ ⟨x, rfl⟩
    rw [comp_base_apply, hi]
    exact x.property
  have hg : Set.range (i ≫ g).base ⊆ Set.range w.base := by
    rintro _ ⟨x, rfl⟩
    rw [comp_base_apply, ← he]
    exact hf (Set.mem_range_self x)
  refine ⟨_, i, inferInstance, ⟨⟨z, hy⟩, hi _⟩, ?_⟩
  let a := IsOpenImmersion.lift w _ hf
  let b := IsOpenImmersion.lift w _ hg
  have ha : a ≫ w = i ≫ f := IsOpenImmersion.lift_fac _ _ _
  have hb : b ≫ w = i ≫ g := IsOpenImmersion.lift_fac _ _ _
  have hab : a = b := by
    refine dense_unique S Q hQ (isSheafy_of_isOpenImmersion hZ i)
      (fun n ↦ w ≫ T.level n) hD ?_
    intro n
    rw [← Category.assoc, ← Category.assoc, ha, hb, Category.assoc, Category.assoc, h]
  rw [← ha, ← hb, hab]

end ScottishTwentyFive.Eventual.Rigid
end
