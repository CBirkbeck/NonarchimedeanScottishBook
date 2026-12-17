module

public import LocalPerfectoid.Questions.Q18.FullSite

/-! # Lifting a point of an étale map to a finite étale chart -/

@[expose] public section
noncomputable section

namespace ScottishEighteen.Patch.Chart

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.AdicSpace
open CategoryTheory TopologicalSpace

variable {A B C D : Chart}

theorem choose_rational [IsStablyUniform A.R] {a : A.X} {U : Set A.X}
    (h : a ∈ U) (ho : IsOpen U) :
    ∃ (B : Chart) (l : Hom A B) (V : Set A.Val), IsStablyUniform B.R ∧
      Open l V ∧ V ∈ spaRationalFamily A.pair.plus ∧
      a ∈ Set.range (map l).base ∧ Set.range (map l).base ⊆ U := by
  have ha : A.point a ∈ A.point.symm ⁻¹' U := by simpa using h
  obtain ⟨V, hV, hx, hs⟩ :=
    (isTopologicalBasis_spaRationalFamily A.pair.plus).exists_subset_of_mem_open
    ha (ho.preimage A.point.symm.continuous)
  obtain ⟨B, l, hl, -, st⟩ := rational hV
  refine ⟨B, l, V, st inferInstance, hl, hV, hl.image.symm ▸ hx, ?_⟩
  rw [hl.image]
  intro y hy
  simpa using hs hy

theorem refine_rational [IsStablyUniform A.R] {l : Hom A B} {g : Hom B C}
    (hi : PreAdicSpace.IsOpenImmersion (map l)) (hg : g.IsFiniteEtale) (b : C.X) :
    ∃ (D E : Chart) (r : Hom A D) (t : Hom D E) (V : Set A.Val) (d : E.X)
      (j : E.XSpace ⟶ C.XSpace), IsStablyUniform D.R ∧
      Open r V ∧ V ∈ spaRationalFamily A.pair.plus ∧ t.IsFiniteEtale ∧
      j.hom.base d = b ∧ j ≫ morphism g ≫ morphism l = morphism t ≫ morphism r := by
  let F := map g ≫ map l
  let M : Model F l := ⟨C, g, hg, 𝟙 _, inferInstance, by
    ext x
    exact ⟨fun _ ↦ ⟨(map g).base x, (PreAdicSpace.comp_base_apply _ _ _).symm⟩,
      fun _ ↦ ⟨x, PreAdicSpace.id_base_apply _ _⟩⟩, Category.id_comp _⟩
  let U := Set.range (map l).base
  have hl : Open l (A.point.symm ⁻¹' U) := ⟨hi, by
    ext x
    simp only [U, Set.mem_preimage, Homeomorph.symm_apply_apply]⟩
  have hb : F.base b ∈ U := ⟨(map g).base b, (PreAdicSpace.comp_base_apply _ _ _).symm⟩
  obtain ⟨D, r, V, st, hr, hV, hb', hs⟩ := choose_rational (A := A) hb hi.base_open.isOpen_range
  have hsu : V ⊆ A.point.symm ⁻¹' U := by
    intro y hy
    apply hs
    rw [hr.image]
    simpa using hy
  obtain ⟨N⟩ := M.refine hl hr hsu hV
  obtain ⟨d, hd⟩ : b ∈ Set.range N.i.base := N.image.symm ▸ hb'
  exact ⟨D, N.source, r, N.x, V, d, ObjectProperty.homMk N.i, st, hr, hV, N.et, hd,
    InducedCategory.hom_ext N.comm⟩

/-- Any point of an étale map to a stably uniform affinoid lifts from an open in a finite étale
chart over a rational subdomain. -/
theorem etale_refinement [IsStablyUniform A.R] {Y : AdicSpace.{0}} {f : Y ⟶ A.XSpace}
    (hf : AdicSpace.IsEtaleLocalDescription f) (y : Y.obj) :
    ∃ (D E : Chart) (r : Hom A D) (t : Hom D E) (V : Set A.Val) (d : E.X)
      (W : Opens E.X), IsStablyUniform D.R ∧
      Open r V ∧ V ∈ spaRationalFamily A.pair.plus ∧ t.IsFiniteEtale ∧
      (map t ≫ map r).base d = f.hom.base y ∧ d ∈ W ∧
      ∃ k : E.XSpace.restrict W ⟶ Y,
        k ≫ f = E.XSpace.ofRestrict W ≫ morphism t ≫ morphism r := by
  obtain ⟨e⟩ := hf.exists_affinoid_factorization y
  let B : Chart := ⟨e.data.Target, e.data.targetPair, e.data.isSheafyTarget⟩
  let C : Chart := ⟨e.data.Source, e.data.sourcePair, e.data.isSheafySource⟩
  let g : Hom B C := e.data.pairHom
  obtain ⟨l, hl⟩ := full (A := A) (B := B) e.i.hom
  have hl' : morphism l = e.i := InducedCategory.hom_ext hl
  obtain ⟨u, hu⟩ := e.mem
  let b : C.X := e.j.hom.base u
  have fac : e.u ≫ f = e.j ≫ morphism g ≫ morphism l := by rw [hl']; exact e.fac
  obtain ⟨D, E, r, t, V, d, j, st, hr, hV, ht, hd, hj⟩ := refine_rational (l := l) (g := g)
    (by rw [hl]; infer_instance) e.data.isFiniteEtale b
  let W : Opens E.X := ⟨j.hom.base ⁻¹' Set.range e.j.hom.base,
    e.isOpenImmersion_j.base_open.isOpen_range.preimage j.hom.base.hom.continuous⟩
  refine ⟨D, E, r, t, V, d, W, st, hr, hV, ht, ?_, ?_, ?_⟩
  · have h₁ : e.u.hom ≫ f.hom = e.j.hom ≫ map g ≫ map l := congrArg (fun h ↦ h.hom) fac
    have h₂ : j.hom ≫ map g ≫ map l = map t ≫ map r := congrArg (fun h ↦ h.hom) hj
    rw [← hu, ← PreAdicSpace.comp_base_apply, h₁, ← h₂, PreAdicSpace.comp_base_apply, hd]
    exact (PreAdicSpace.comp_base_apply _ _ _).symm
  · exact show j.hom.base d ∈ Set.range e.j.hom.base from ⟨u, hd.symm⟩
  · obtain ⟨k, hk⟩ := (exists_comp_eq_iff_of_isOpenImmersion e.j
      (E.XSpace.ofRestrict W ≫ j)).mpr (by
        rintro _ ⟨z, rfl⟩
        change ((E.XSpace.ofRestrict W).hom ≫ j.hom).base z ∈ _
        rw [PreAdicSpace.comp_base_apply, ofRestrict_base_apply]
        exact z.property)
    exact ⟨k ≫ e.u, by rw [Category.assoc, fac, ← Category.assoc, hk, Category.assoc, hj]⟩

end ScottishEighteen.Patch.Chart
end
