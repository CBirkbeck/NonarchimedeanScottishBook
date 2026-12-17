module

public import LocalPerfectoid.Questions.Q18.Model

/-! # Finite étale models near a point -/

@[expose] public section
noncomputable section

namespace ScottishEighteen.Patch.Chart

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.PreAdicSpace
open CategoryTheory TopologicalSpace TauCeti.AdicSpace

theorem range_iso_restrict {Y X : PreAdicSpace.{0}} (V : Opens Y)
    (e : Y.restrict V.isOpenEmbedding ≅ X) :
    Set.range (e.inv ≫ Y.ofRestrict V.isOpenEmbedding).base = (V : Set Y) := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    rw [comp_base_apply]
    exact (e.inv.base x).property
  · intro h
    let z : Y.restrict V.isOpenEmbedding := ⟨y, h⟩
    refine ⟨e.hom.base z, ?_⟩
    rw [comp_base_apply, ← comp_base_apply e.hom e.inv, e.hom_inv_id, id_base_apply]
    rfl

variable {A : Chart} {Y : AdicSpace.{0}} {f : Y ⟶ ofPair A.pair A.sheaf}

theorem chart_at (hf : AdicSpace.IsFiniteEtale f) (a : A.Val) :
    ∃ V : Set A.Val, IsOpen V ∧ a ∈ V ∧ ∃ (B : Chart) (l : Hom A B),
      Open l V ∧ Nonempty (Model f.hom l) := by
  obtain ⟨e⟩ := hf.exists_ofPair_chart (A.point.symm a)
  let V := A.point.symm ⁻¹' (e.V : Set A.X)
  let B : Chart := ⟨e.data.Target, e.data.targetPair, e.data.isSheafyTarget⟩
  let C : Chart := ⟨e.data.Source, e.data.sourcePair, e.data.isSheafySource⟩
  let x : Hom B C := e.data.pairHom
  let t : B.X ⟶ A.X := e.targetIso.inv ≫ A.X.ofRestrict e.V.isOpenEmbedding
  let i : C.X ⟶ Y.obj := e.sourceIso.inv ≫ Y.obj.ofRestrict _
  obtain ⟨l, hl⟩ := full t
  have hr : Set.range (map l).base = (e.V : Set A.X) := by
    rw [hl]
    exact range_iso_restrict e.V e.targetIso
  refine ⟨V, e.V.isOpen.preimage A.point.symm.continuous, e.mem, B, l,
    ⟨by rw [hl]; unfold t; infer_instance, ?_⟩, ⟨⟨C, x, e.data.isFiniteEtale, i, ?_, ?_, ?_⟩⟩⟩
  · rw [hr]
    ext z
    simp only [V, Set.mem_preimage, Homeomorph.symm_apply_apply]
  · unfold i
    infer_instance
  · rw [hr]
    exact range_iso_restrict ((Opens.map f.hom.base).obj e.V) e.sourceIso
  · rw [hl]
    unfold i
    rw [Category.assoc, e.fac, Iso.inv_hom_id_assoc]

/-- The target-local definition in Tau Ceti supplies every leaf required
by the Laurent-tree descent principle. The original local target need
only be sheafy, and may have no given uniformity. -/
theorem leaf (hf : AdicSpace.IsFiniteEtale f) (a : A.Val) :
    ∃ V : Set A.Val, IsOpen V ∧ a ∈ V ∧
      ∀ W ∈ spaRationalFamily A.pair.plus, W ⊆ V → HasModel f.hom W := by
  obtain ⟨V, ho, ha, B, l, hl, ⟨M⟩⟩ := chart_at hf a
  exact ⟨V, ho, ha, fun _ hw hs _ _ _ hr ↦ M.refine hl hr hs hw⟩

end ScottishEighteen.Patch.Chart
end
