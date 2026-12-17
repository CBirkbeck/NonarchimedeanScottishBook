module
public import LocalPerfectoid.Questions.Q18.FrameLifts

/-! # Standard analytic frame levels and reduction morphisms -/

@[expose] public section
noncomputable section

namespace ScottishEighteen.Affinoid.Site

open CategoryTheory Opposite TauCeti TauCeti.Huber TauCeti.AdicSpace
open TauCeti.ValuationSpectrum TopologicalSpace Patch
open Chart (Hom Open map morphism point_map map_comp)
open Frames

variable {R : Type} [CommRing R] [UniformSpace R] [IsTopologicalRing R]
    [IsTateRing R] [IsStablyUniform R] {S : Pair R}
    {U V W X Y Z : Etale S} {P : (Etale S)ᵒᵖ ⥤ Type}

theorem Works.change (i : X ⟶ Y) (j : Y ⟶ X) (hij : i ≫ j = 𝟙 _) (hji : j ≫ i = 𝟙 _)
    {z : P.obj (op Y)} (hz : ∀ U, Works U P z) :
    ∀ U, Works U P (P.map i.op z) := by
  intro U v
  obtain ⟨b, hb, hb'⟩ := hz U v
  refine ⟨b ≫ j, ?_, ?_⟩
  · dsimp only
    rw [← types_comp_apply, ← P.map_comp, ← op_comp, Category.assoc, hji, Category.comp_id]
    exact hb
  intro c hc
  have he : c ≫ i = b := hb' _
    (by dsimp only; rw [op_comp, Functor.map_comp, types_comp_apply]; exact hc)
  rw [← he, Category.assoc, hij, Category.comp_id]

variable [IsUniformAddGroup R] [CompleteSpace R] [T2Space R]
    {L K : AbSheaf (S := S)} {p d n : ℕ} [Fact p.Prime]
    {B C : CommAlgCat.FiniteEtale.{0} R}

attribute [local instance] Affinoid.topology Affinoid.module Affinoid.uniformGroup
  Affinoid.topRing Affinoid.tate Affinoid.comp Affinoid.t2 Affinoid.stable

theorem standard_works (h : FiniteLocal L (Vectors p d n)) :
    ∃ (D : CommAlgCat.FiniteEtale.{0} R) (w : FullFrame L p d n (obj (standard S D))),
      ∀ Z : Etale S, Works Z (frames L p d n) (Y := obj (standard S D)) w := by
  obtain ⟨Y, u, hy, hu, z, hz⟩ := represented_frame h
  obtain ⟨D, ⟨e⟩⟩ := includes S Y.sheaf u hu
  let i : obj (standard S D.unop) ⟶ object hy := ObjectProperty.homMk e.hom
  let j : object hy ⟶ obj (standard S D.unop) := ObjectProperty.homMk e.inv
  have hij : i ≫ j = 𝟙 _ := InducedCategory.hom_ext e.hom_inv_id
  have hji : j ≫ i = 𝟙 _ := InducedCategory.hom_ext e.inv_hom_id
  exact ⟨D.unop, _, Works.change i j hij hji hz⟩

theorem frame_surjective (h : FiniteLocal L (Vectors p d n))
    (w : FullFrame L p d n (obj (standard S B)))
    (hw : ∀ Z : Etale S, Works Z (frames L p d n) (Y := obj (standard S B)) w) :
    Function.Surjective (Affinoid.adic S B).hom.hom.base := by
  intro x
  obtain ⟨Y, y, rfl, ⟨e⟩⟩ := h x
  have hm : IsBasis p n (fun j : Fin d ↦ Pi.single j 1) := ⟨AddEquiv.refl _, fun _ ↦ rfl⟩
  obtain ⟨b, -⟩ := (hw Y (show FullFrame L p d n Y from ⟨_, const_frame e hm⟩)).exists
  refine ⟨base b y, ?_⟩
  exact (PreAdicSpace.comp_base_apply _ _ _).symm.trans
    (congrArg (fun f ↦ f.hom.base y) (Over.w b.hom))

theorem frame_arrow (h : FiniteLocal L (Vectors p d (n + 1))) (h' : FiniteLocal K (Vectors p d n))
    (f : L ⟶ K) (hf : HasLocalLifts f)
    (w : FullFrame L p d (n + 1) (obj (standard S C)))
    (hw : ∀ Z : Etale S, Works Z (frames L p d (n + 1)) (Y := obj (standard S C)) w)
    (z : FullFrame K p d n (obj (standard S B)))
    (hz : ∀ Z : Etale S, Works Z (frames K p d n) (Y := obj (standard S B)) z) :
    ∃ t : B ⟶ C, Function.Surjective (adicMap S t).left.hom.base ∧
      ∀ j, K.obj.map (Site.lift ((equivalence S).functor.map t.op)).op (z.val j) =
        f.hom.app (op (obj (standard S C))) (w.val j) := by
  let W := obj (standard S C)
  let Z := obj (standard S B)
  let r : FullFrame K p d n W := ⟨_, reduce_test h f hf w⟩
  obtain ⟨a, ha⟩ := (hz W r).exists
  have ha' (j) : K.obj.map a.op (z.val j) = f.hom.app _ (w.val j) :=
    congrArg (fun t : FullFrame K p d n W ↦ t.val j) ha
  have ho : Function.Surjective (base a) := by
    intro x
    obtain ⟨Y, b, y, q, hy, hq⟩ := lift_at h h' f hf z x
    obtain ⟨c, hc⟩ := (hw Y q).exists
    have hc' (j) : L.obj.map c.op (w.val j) = q.val j :=
      congrArg (fun t : FullFrame L p d (n + 1) Y ↦ t.val j) hc
    have he : c ≫ a = b := by
      apply (hz Y (pullFrame b z)).unique _ rfl
      refine Subtype.ext (funext fun j ↦ ?_)
      change K.obj.map (c ≫ a).op (z.val j) = K.obj.map b.op (z.val j)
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
