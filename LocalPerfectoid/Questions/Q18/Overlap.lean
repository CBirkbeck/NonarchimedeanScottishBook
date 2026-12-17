module

public import LocalPerfectoid.Questions.Q18.Model

/-! # The intersection of two affinoid models -/

@[expose] public section
noncomputable section

namespace ScottishEighteen.Patch.Chart

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.PreAdicSpace
open CategoryTheory

variable {A B C D : Chart} {Y : PreAdicSpace.{0}} {f : Y ⟶ A.X}
    {V W : Set A.Val} {l : Hom A B} {r : Hom A C}

theorem Model.intersection (M : Model f l) (N : Model f r) (hr : Open r W)
    {Z : Chart} {u : Hom M.source Z} (hu : Open u ((M.x.comp l).spaComap ⁻¹' W)) :
    Set.range (map u ≫ M.i).base = Set.range M.i.base ∩ Set.range N.i.base := by
  rw [M.over hu, N.image, hr.image]

/-- Identify the actual intersection of two source charts using a single
affinoid localization. The second map is recovered by full faithfulness. -/
theorem Model.common (M : Model f l) (N : Model f r) (hl : Open l V) (hr : Open r W)
    (hw : W ∈ spaRationalFamily A.pair.plus) :
    ∃ (Z : Chart) (u : Hom M.source Z) (v : Hom N.source Z),
      Open u ((M.x.comp l).spaComap ⁻¹' W) ∧ Open v ((N.x.comp r).spaComap ⁻¹' V) ∧
      Overlap M.i N.i (map u) (map v) := by
  obtain ⟨Z, u, hu, -⟩ :=
    rational (A := M.source) ((M.x.comp l).spaComap_preimage_mem_spaRationalFamily_of_isTateRing hw)
  have := hu.immersion
  have := M.imm
  have := N.imm
  have h := M.intersection N hr hu
  have hs : Set.range (map u ≫ M.i).base ⊆ Set.range N.i.base := h.le.trans Set.inter_subset_right
  obtain ⟨v, hv⟩ := full (B := Z) (A := N.source) (IsOpenImmersion.lift _ _ hs)
  have e : map u ≫ M.i = map v ≫ N.i := by rw [hv, IsOpenImmersion.lift_fac]
  refine ⟨Z, u, v, hu, ⟨by rw [hv]; infer_instance, ?_⟩, e, h⟩
  rw [range_factor (map v) N.i, ← e, h, Set.preimage_inter]
  have ha : N.i.base ⁻¹' Set.range N.i.base = Set.univ :=
    Set.eq_univ_of_forall fun _ ↦ Set.mem_range_self _
  rw [ha, Set.inter_univ, M.image, hl.image]
  ext y
  simp only [Set.mem_preimage, ← comp_base_apply, N.comm, ← map_comp, point_map]

variable {t : Hom A B} {b : Hom B C} {c : Hom B D}

theorem Model.compatible (M : Model f (b.comp t)) (N : Model f (c.comp t))
    (ht : Open t V) {Z : Chart} {u : Hom M.source Z} {v : Hom N.source Z}
    (e : map u ≫ M.i = map v ≫ N.i) :
    u.comp (M.x.comp b) = v.comp (N.x.comp c) := by
  apply ht.cancel
  apply faithful
  have h := congrArg (fun j ↦ j ≫ f) e
  simp only [Category.assoc, M.comm, N.comm, map_comp] at h
  simpa only [map_comp, Category.assoc] using h

end ScottishEighteen.Patch.Chart
end
