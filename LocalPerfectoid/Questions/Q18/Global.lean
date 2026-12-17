module

public import LocalPerfectoid.Questions.Q18.Cut
public import LocalPerfectoid.Questions.Q18.Adic

/-! # Finite étale maps to an affinoid come from finite étale pairs -/

@[expose] public section
noncomputable section

namespace ScottishEighteen.Patch.Chart

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.PreAdicSpace
open CategoryTheory ScottishNine.LaurentTree TopologicalSpace AdicSpace

section Empty

variable {X Y : PreAdicSpace.{0}}

theorem empty_hom (hX : isSheafy X) [IsEmpty X] : Nonempty (X ⟶ Y) := by
  let U : Empty → Opens X := fun e ↦ e.elim
  have h : ⨆ i, U i = ⊤ := eq_top_iff.mpr fun x _ ↦ isEmptyElim x
  exact ⟨glueMorphisms hX U h (fun e ↦ e.elim) (fun e ↦ e.elim)⟩

theorem empty_iso (hX : isSheafy X) (hY : isSheafy Y) [IsEmpty X] (g : Y ⟶ X) : IsIso g := by
  obtain ⟨a⟩ := empty_hom (Y := Y) hX
  exact ⟨a, hom_ext_of_forall_exists_isOpenImmersion hY (fun y ↦ isEmptyElim (g.base y)),
    hom_ext_of_forall_exists_isOpenImmersion hX (fun x ↦ isEmptyElim x)⟩

end Empty

variable {A : Chart} {Y : AdicSpace.{0}} {f : Y ⟶ ofPair A.pair A.sheaf}

theorem id_range (X : PreAdicSpace.{0}) : Set.range (𝟙 X : X ⟶ X).base = Set.univ :=
  Set.eq_univ_of_forall fun x ↦ ⟨x, id_base_apply X x⟩

/-- Globalize the target-local finite étale presentation over any complete
Hausdorff stably uniform Tate pair. -/
theorem global_model [IsStablyUniform A.R] (hf : AdicSpace.IsFiniteEtale f) :
    Nonempty (Model f.hom (Pair.Hom.id A.pair)) := by
  have hy := Y.property.isSheafy
  have hid : Open (Pair.Hom.id A.pair) Set.univ := by
    constructor
    · rw [map_id]; infer_instance
    · rw [map_id, id_range, Set.preimage_univ]
  rcases isEmpty_or_nonempty A.Val with hem | hne
  · have : IsEmpty A.X := Function.isEmpty A.point
    have := empty_iso A.sheafy hy f.hom
    refine ⟨⟨A, Pair.Hom.id A.pair, Pair.Hom.isFiniteEtale_id _, inv f.hom, inferInstance, ?_, ?_⟩⟩
    · ext y
      exact isEmptyElim (f.hom.base y)
    · rw [map_id, IsIso.inv_hom_id, Category.id_comp]
  choose V ho hm hleaf using leaf hf
  have hc : ⋃ i, V i = Set.univ := Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ⟨x, hm x⟩
  obtain ⟨P, -⟩ := A.sheaf.exists_compatible_isSheaf
  have H := ScottishNine.LaurentTree.global (P := P) A.pair.plus V ho hc _
    (cuts hy f.hom P) (fun q hq i hs ↦ hleaf i _ (rat_domain hq) hs)
  change HasModel f.hom (domain A.pair.plus (PairOfDefinition.Presentation.trivial P)) at H
  rw [domain_trivial] at H
  exact H A _ hid

theorem presentation [IsStablyUniform A.R] (hf : AdicSpace.IsFiniteEtale f) :
    ∃ (C : Chart) (x : Hom A C), x.IsFiniteEtale ∧
      ∃ e : ofPair C.pair C.sheaf ≅ Y, e.hom ≫ f = comapOfPair A.sheaf C.sheaf x := by
  obtain ⟨M⟩ := global_model hf
  have := M.imm
  have he : Set.range M.i.base = Set.range (𝟙 Y.obj : Y.obj ⟶ Y.obj).base := by
    rw [M.image, map_id, id_range, id_range, Set.preimage_univ]
  let e := IsOpenImmersion.isoOfRangeEq M.i (𝟙 Y.obj) he
  have h : e.hom = M.i := by
    rw [← Category.comp_id e.hom]
    exact IsOpenImmersion.isoOfRangeEq_hom_comp ..
  refine ⟨M.source, M.x, M.et, ObjectProperty.isoMk PreAdicSpace.isAdic e, ?_⟩
  apply InducedCategory.hom_ext
  change e.hom ≫ f.hom = map M.x
  rw [h, M.comm, map_id, Category.comp_id]

end ScottishEighteen.Patch.Chart

namespace ScottishEighteen.Affinoid

open TauCeti TauCeti.Huber TauCeti.AdicSpace CategoryTheory

variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [IsTateRing A] [CompleteSpace A] [T2Space A] [IsStablyUniform A]
    (S : Pair A)

/-- The full subcategory used for the geometric fibre and monodromy
classification contains exactly the target-locally finite étale adic maps. -/
theorem covers_iff (Y : Over (overBase S)) :
    (realize S).essImage Y ↔ AdicSpace.IsFiniteEtale Y.hom := by
  refine ⟨fun h ↦ etale_cover S ⟨Y, h⟩, fun h ↦ ?_⟩
  let hS := isSheafyForEveryPresentation_of_isStablyUniform S.isRingOfIntegralElements
  let T : Patch.Chart := ⟨A, S, hS⟩
  obtain ⟨C, x, hx, e, he⟩ := Patch.Chart.presentation (A := T) (f := Y.hom) h
  obtain ⟨B, ⟨i⟩⟩ := includes S C.sheaf x hx
  let j : Over.mk (comapOfPair hS C.sheaf x) ≅ Y := Over.isoMk e he
  exact ⟨B, ⟨i ≪≫ j⟩⟩

end ScottishEighteen.Affinoid
end
