module

public import LocalPerfectoid.Questions.Q18.CompletedFrames
public import LocalPerfectoid.Questions.Q18.TowerMap

/-! # Finite étale spaces representing vectors in the local system -/

@[expose] public section
noncomputable section
namespace ScottishEighteen.Affinoid.Site

open CategoryTheory Opposite TauCeti TauCeti.Huber TauCeti.AdicSpace
open TauCeti.ValuationSpectrum TopologicalSpace Patch
open Chart (Hom Open map morphism point_map map_comp)
open Frames

variable {R : Type} [CommRing R] [UniformSpace R] [IsTopologicalRing R]
    [IsTateRing R] [IsStablyUniform R] {S : Pair R}
    [IsUniformAddGroup R] [CompleteSpace R] [T2Space R]
    {L K : AbSheaf (S := S)} {p n : ℕ} [Fact p.Prime]
    {B C : CommAlgCat.FiniteEtale.{0} R}

attribute [local instance] Affinoid.topology Affinoid.module Affinoid.uniformGroup
  Affinoid.topRing Affinoid.tate Affinoid.comp Affinoid.t2 Affinoid.stable

/-- Represent the whole finite module, including the zero vector.
The rank may vary on the base. -/
theorem vector_standard (h : VariableFree L p n) :
    ∃ (D : CommAlgCat.FiniteEtale.{0} R) (w : Sections L (obj (standard S D))),
      ∀ Z : Etale S, Works Z (L.obj ⋙ forget _) (Y := obj (standard S D)) w := by
  have hl : ∀ x : (overBase S).obj, ∃ (Y : Etale S) (y : (space Y).obj) (M : Type) (_ : Finite M),
      Y.obj.hom.hom.base y = x ∧ Nonempty (SetLabels (L.obj ⋙ forget _) Y M) := by
    intro x
    obtain ⟨Y, y, d, hy, ⟨e⟩⟩ := h x
    exact ⟨Y, y, Vectors p d n, inferInstance, hy, ⟨{
      coordinates := fun a ↦ (e.coordinates a).toEquiv
      natural := fun a b w v ↦ e.natural a b w v }⟩⟩
  obtain ⟨Y, u, hy, hu, z, hz⟩ := set_represented_vary (forget_sheaf L) hl
  obtain ⟨D, ⟨e⟩⟩ := includes S Y.sheaf u hu
  let i : obj (standard S D.unop) ⟶ object hy := ObjectProperty.homMk e.hom
  let j : object hy ⟶ obj (standard S D.unop) := ObjectProperty.homMk e.inv
  have hij : i ≫ j = 𝟙 _ := InducedCategory.hom_ext e.hom_inv_id
  have hji : j ≫ i = 𝟙 _ := InducedCategory.hom_ext e.inv_hom_id
  exact ⟨D.unop, _, Works.change i j hij hji hz⟩

omit [Fact p.Prime] in
/-- Reduction of vectors induces a surjective transition. -/
theorem vector_arrow (f : L ⟶ K) (h : VariableReduction f p n)
    (w : Sections L (obj (standard S C)))
    (hw : ∀ Z : Etale S, Works Z (L.obj ⋙ forget _) (Y := obj (standard S C)) w)
    (z : Sections K (obj (standard S B)))
    (hz : ∀ Z : Etale S, Works Z (K.obj ⋙ forget _) (Y := obj (standard S B)) z) :
    ∃ t : B ⟶ C, Function.Surjective (adicMap S t).left.hom.base ∧
      K.obj.map (Site.lift ((equivalence S).functor.map t.op)).op z =
        f.hom.app (op (obj (standard S C))) w := by
  let W := obj (standard S C)
  let Z := obj (standard S B)
  obtain ⟨a, ha⟩ := (hz W (f.hom.app (op W) w)).exists
  have ha' : K.obj.map a.op z = f.hom.app _ w := ha
  have ho : Function.Surjective (base a) := by
    intro x
    obtain ⟨Y, b, y, d, hy, hb⟩ := rank_at h Z x
    obtain ⟨q, hq⟩ := Reduction.surjective hb (K.obj.map b.op z)
    obtain ⟨c, hc⟩ := (hw Y q).exists
    have hc' : L.obj.map c.op w = q := hc
    have he : c ≫ a = b := by
      apply (hz Y (K.obj.map b.op z)).unique _ rfl
      change K.obj.map (c ≫ a).op z = K.obj.map b.op z
      rw [op_comp, Functor.map_comp, AddCommGrpCat.comp_apply, ha',
        ← AddCommGrpCat.comp_apply, ← f.hom.naturality, AddCommGrpCat.comp_apply, hc', hq]
    exact ⟨base c y, (base_apply c a y).symm.trans (by rw [he, hy])⟩
  let b : standard S C ⟶ standard S B := ObjectProperty.homMk a.hom
  let t := (equivalence S).functor.preimage b
  have ht : Site.lift ((equivalence S).functor.map t) = a := by
    rw [show (equivalence S).functor.map t = b from Functor.map_preimage _ _]
    rfl
  refine ⟨t.unop, ?_, ?_⟩
  · change Function.Surjective (base (Site.lift ((equivalence S).functor.map t)))
    rw [ht]
    exact ho
  · rw [Quiver.Hom.op_unop, ht]
    exact ha'

end ScottishEighteen.Affinoid.Site
end
