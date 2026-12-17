module

public import LocalPerfectoid.Questions.Q18.LocalModel

/-! # Refining étale tests by finite étale charts -/

@[expose] public section
noncomputable section

namespace ScottishEighteen.Affinoid.Site

open CategoryTheory Opposite TauCeti TauCeti.Huber TauCeti.AdicSpace
open TauCeti.ValuationSpectrum TopologicalSpace Patch
open Chart (Hom Open map morphism point_map map_comp)

variable {R : Type} [CommRing R] [UniformSpace R] [IsTopologicalRing R]
    [IsTateRing R] [IsStablyUniform R] {S : Pair R}
    [IsUniformAddGroup R] [CompleteSpace R] [T2Space R]
    {L : AbSheaf (S := S)} {M : Type} [AddCommGroup M] [Finite M]
    {A B C D : Chart} {P : (Etale S)ᵒᵖ ⥤ Type}

open Chart (full choose_rational)

theorem refine_into [IsStablyUniform A.R] {l : Hom A B} {g : Hom B C}
    (hi : PreAdicSpace.IsOpenImmersion (map l)) (hg : g.IsFiniteEtale) (b : C.X)
    {W : Set A.X} (hw : IsOpen W) (hm : (map g ≫ map l).base b ∈ W) :
    ∃ (D E : Chart) (r : Hom A D) (t : Hom D E) (V : Set A.Val) (d : E.X)
      (j : E.XSpace ⟶ C.XSpace), IsStablyUniform D.R ∧
      Open r V ∧ V ∈ spaRationalFamily A.pair.plus ∧ t.IsFiniteEtale ∧
      PreAdicSpace.IsOpenImmersion j.hom ∧ Set.range (map r).base ⊆ W ∧
      j.hom.base d = b ∧ j ≫ morphism g ≫ morphism l = morphism t ≫ morphism r := by
  let F := map g ≫ map l
  let M : Chart.Model F l := ⟨C, g, hg, 𝟙 _, inferInstance, by
    ext x
    exact ⟨fun _ ↦ ⟨(map g).base x, (PreAdicSpace.comp_base_apply _ _ _).symm⟩,
      fun _ ↦ ⟨x, PreAdicSpace.id_base_apply _ _⟩⟩, Category.id_comp _⟩
  let U := Set.range (map l).base
  have hl : Open l (A.point.symm ⁻¹' U) := ⟨hi, by
    ext x
    simp only [U, Set.mem_preimage, Homeomorph.symm_apply_apply]⟩
  have hb : F.base b ∈ U := ⟨(map g).base b, (PreAdicSpace.comp_base_apply _ _ _).symm⟩
  obtain ⟨D, r, V, st, hr, hV, hb', hs⟩ := choose_rational (A := A)
    (show F.base b ∈ U ∩ W from ⟨hb, hm⟩) (hi.base_open.isOpen_range.inter hw)
  have hsu : V ⊆ A.point.symm ⁻¹' U := by
    intro y hy
    apply Set.inter_subset_left (s := U) (t := W)
    apply hs
    rw [hr.image]
    simpa using hy
  obtain ⟨N⟩ := M.refine hl hr hsu hV
  obtain ⟨d, hd⟩ : b ∈ Set.range N.i.base := N.image.symm ▸ hb'
  exact ⟨D, N.source, r, N.x, V, d, ObjectProperty.homMk N.i, st, hr, hV, N.et, N.imm,
    hs.trans Set.inter_subset_right, hd,
    InducedCategory.hom_ext N.comm⟩

/-- Around each point of an étale test over an open base, take an
affinoid open in a finite étale chart lying over that same base. -/
theorem test_chart {l₀ : Hom (std S) A} (hl₀ : PreAdicSpace.IsOpenImmersion (map l₀))
    {Y : AdicSpace.{0}} {f' : Y ⟶ overBase S} (hf : IsEtaleLocalDescription f')
    (y : Y.obj) (hy : f'.hom.base y ∈ Set.range (map l₀).base) :
    ∃ (V F D : Chart) (v : Hom (std S) V) (s : Hom V F) (q : Hom A F)
      (i : Hom F D) (k : D.XSpace ⟶ Y),
      IsStablyUniform F.R ∧ IsStablyUniform D.R ∧
      PreAdicSpace.IsOpenImmersion (map v) ∧ s.IsFiniteEtale ∧
      PreAdicSpace.IsOpenImmersion (map i) ∧ PreAdicSpace.IsOpenImmersion k.hom ∧
      y ∈ Set.range k.hom.base ∧ morphism q ≫ morphism l₀ = morphism s ≫ morphism v ∧
      k ≫ f' = morphism i ≫ morphism q ≫ morphism l₀ := by
  let f : Y ⟶ (std S).XSpace := f'
  obtain ⟨e⟩ := hf.exists_affinoid_factorization y
  let B : Chart := ⟨e.data.Target, e.data.targetPair, e.data.isSheafyTarget⟩
  let C : Chart := ⟨e.data.Source, e.data.sourcePair, e.data.isSheafySource⟩
  let g : Hom B C := e.data.pairHom
  obtain ⟨l, hl⟩ := full (A := std S) (B := B) e.i.hom
  have hl' : morphism l = e.i := InducedCategory.hom_ext hl
  obtain ⟨u, hu⟩ := e.mem
  let b : C.X := e.j.hom.base u
  have fac : e.u ≫ f = e.j ≫ morphism g ≫ morphism l := by rw [hl']; exact e.fac
  obtain ⟨D, E, r, t, V, d, j, st, hr, hV, ht, hi, hsub, hd, hj⟩ := refine_into (l := l) (g := g)
    (by rw [hl]; infer_instance) e.data.isFiniteEtale b
    hl₀.base_open.isOpen_range (by
      change (map g ≫ map l).base (e.j.hom.base u) ∈ _
      rw [← PreAdicSpace.comp_base_apply, ← show e.u.hom ≫ f.hom =
        e.j.hom ≫ map g ≫ map l from congrArg (fun j ↦ j.hom) fac,
        PreAdicSpace.comp_base_apply, hu]
      exact hy)
  have := stable ht
  let W := j.hom.base ⁻¹' Set.range e.j.hom.base
  have hw : IsOpen W :=
    e.isOpenImmersion_j.base_open.isOpen_range.preimage j.hom.base.hom.continuous
  obtain ⟨H, i, _, hs, ho, -, ⟨a, ha⟩, hu'⟩ := choose_rational (A := E)
    (show d ∈ W from ⟨u, hd.symm⟩) hw
  have him : Set.range (map i ≫ j.hom).base ⊆ Set.range e.j.hom.base := by
    rintro _ ⟨a, rfl⟩
    rw [PreAdicSpace.comp_base_apply]
    exact hu' (Set.mem_range_self _)
  have := ho.immersion
  let w := PreAdicSpace.IsOpenImmersion.lift e.j.hom (map i ≫ j.hom) him
  have hw' : w ≫ e.j.hom = map i ≫ j.hom := PreAdicSpace.IsOpenImmersion.lift_fac _ _ _
  have ha' : w.base a = u := by
    apply e.isOpenImmersion_j.base_open.injective
    rw [← PreAdicSpace.comp_base_apply, hw', PreAdicSpace.comp_base_apply, ha]
    exact hd
  let k : H.XSpace ⟶ Y := ObjectProperty.homMk (w ≫ e.u.hom)
  obtain ⟨q, hq⟩ := full (A := A) (B := E)
    (PreAdicSpace.IsOpenImmersion.lift _ (map t ≫ map r) (show Set.range (map t ≫ map r).base ⊆
      Set.range (map l₀).base by
        rintro _ ⟨a, rfl⟩
        rw [PreAdicSpace.comp_base_apply]
        exact hsub (Set.mem_range_self _)))
  have he : morphism q ≫ morphism l₀ = morphism t ≫ morphism r := by
    apply InducedCategory.hom_ext
    change map q ≫ map l₀ = map t ≫ map r
    rw [hq, PreAdicSpace.IsOpenImmersion.lift_fac]
  refine ⟨D, E, H, r, t, q, i, k, inferInstance, hs, hr.immersion, ht, ho.immersion,
    inferInstanceAs (PreAdicSpace.IsOpenImmersion (w ≫ e.u.hom)), ⟨a, ?_⟩, he, ?_⟩
  · exact (PreAdicSpace.comp_base_apply _ _ _).trans ((congrArg e.u.hom.base ha').trans hu)
  · rw [he, ← hj]
    apply InducedCategory.hom_ext
    change (w ≫ e.u.hom) ≫ f.hom = map i ≫ j.hom ≫ map g ≫ map l
    rw [Category.assoc, show e.u.hom ≫ f.hom = e.j.hom ≫ map g ≫ map l from
      congrArg (fun t ↦ t.hom) fac, ← Category.assoc, hw', Category.assoc]

end ScottishEighteen.Affinoid.Site
end
