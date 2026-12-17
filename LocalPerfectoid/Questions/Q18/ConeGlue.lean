module
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.GlueMorphisms

/-! # Gluing a cone with varying targets on affinoid charts -/

public section
namespace ScottishEighteen.Affinoid.Successive

open TauCeti TopologicalSpace CategoryTheory CategoryTheory.Limits PreAdicSpace

variable {X : ℕ → PreAdicSpace.{0}} {Y Z : PreAdicSpace.{0}}

/-- Local lifts to the vertex suffice if the projections detect
equality of morphisms from all sheafy sources. -/
theorem glue_cone (l : ∀ i, Y ⟶ X i)
    (hu : ∀ {W : PreAdicSpace.{0}}, isSheafy W → ∀ {f g : W ⟶ Y},
      (∀ i, f ≫ l i = g ≫ l i) → f = g)
    (hZ : isSheafy Z) (L : ∀ i, Z ⟶ X i)
    (h : ∀ z : Z, ∃ (D : PreAdicSpace.{0}) (i : D ⟶ Z), IsOpenImmersion i ∧
      z ∈ Set.range i.base ∧ ∃ g : D ⟶ Y, ∀ n, g ≫ l n = i ≫ L n) :
    ∃! f : Z ⟶ Y, ∀ n, f ≫ l n = L n := by
  have loc (z : Z) : ∃ U : Opens Z, z ∈ U ∧ ∃ g : Z.restrict U.isOpenEmbedding ⟶ Y,
      ∀ n, g ≫ l n = Z.ofRestrict U.isOpenEmbedding ≫ L n := by
    obtain ⟨D, i, hi, hz, g, hg⟩ := h z
    let U : Opens Z := ⟨Set.range i.base, i.isOpenEmbedding.isOpen_range⟩
    let e := IsOpenImmersion.isoRestrictOfRangeEq i (O := U) rfl
    have he : e.inv ≫ i = Z.ofRestrict U.isOpenEmbedding :=
      IsOpenImmersion.isoRestrictOfRangeEq_inv_comp i (O := U) rfl
    exact ⟨U, hz, e.inv ≫ g, fun n ↦ by rw [Category.assoc, hg, ← Category.assoc, he]⟩
  choose U hz g hg using loc
  have hU : ⨆ z, U z = ⊤ := top_unique (fun z _ ↦ Opens.mem_iSup.mpr ⟨z, hz z⟩)
  let k (z : Z) := Z.ofRestrict (U z).isOpenEmbedding
  have hcomp (x y : Z) : pullback.fst (k x) (k y) ≫ g x = pullback.snd (k x) (k y) ≫ g y := by
    refine hu
      (isSheafy_of_isOpenImmersion hZ (pullback.fst (k x) (k y) ≫ k x)) ?_
    intro n
    rw [Category.assoc, Category.assoc, hg, hg]
    exact pullback.condition_assoc _
  let f := glueMorphisms hZ U hU g hcomp
  have hf (n : ℕ) : f ≫ l n = L n := by
    apply hom_ext_of_ofRestrict hZ U hU
    intro x
    unfold f
    rw [ofRestrict_glueMorphisms_assoc, hg]
  exact ⟨f, hf, fun _ he ↦ hu hZ (fun n ↦ (he n).trans (hf n).symm)⟩

end ScottishEighteen.Affinoid.Successive
