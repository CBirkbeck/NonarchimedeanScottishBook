module

public import LocalPerfectoid.Questions.Q18.Torsor

/-! # Shrinking single-orbit finite étale charts -/

@[expose] public section
noncomputable section
namespace ScottishEighteen.Patch.Chart

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.AdicSpace
open CategoryTheory TopologicalSpace

section Local

variable {Y X Z T : AdicSpace.{0}} {f : Y ⟶ X} {g : Z ⟶ X} {t : T ⟶ X}

/-- The locus on the second space where the map to the base factors
through the first map on an ordinary open neighbourhood. -/
def factors (f : Y ⟶ X) (g : Z ⟶ X) : Set Z.obj :=
  {z | ∃ (U : AdicSpace.{0}) (u : U ⟶ Z) (v : U ⟶ Y),
    PreAdicSpace.IsOpenImmersion u.hom ∧ z ∈ Set.range u.hom.base ∧ v ≫ f = u ≫ g}

theorem factors_open (f : Y ⟶ X) (g : Z ⟶ X) : IsOpen (factors f g) := by
  refine isOpen_iff_forall_mem_open.mpr ?_
  rintro z ⟨U, u, v, hu, hz, he⟩
  exact ⟨_, fun y hy ↦ ⟨U, u, v, hu, hy, he⟩, hu.base_open.isOpen_range, hz⟩

theorem factors_pull (l : T ⟶ Z) (hl : l ≫ g = t)
    {p : T.obj} (h : l.hom.base p ∈ factors f g) : p ∈ factors f t := by
  obtain ⟨U, u, v, hu, hp, he⟩ := h
  let V : Opens T.obj := ⟨l.hom.base ⁻¹' Set.range u.hom.base,
    hu.base_open.isOpen_range.preimage l.hom.base.hom.continuous⟩
  obtain ⟨k, hk⟩ := (exists_comp_eq_iff_of_isOpenImmersion u (T.ofRestrict V ≫ l)).mpr (by
    rintro _ ⟨z, rfl⟩
    change ((T.ofRestrict V).hom ≫ l.hom).base z ∈ _
    rw [PreAdicSpace.comp_base_apply, ofRestrict_base_apply]
    exact z.property)
  exact ⟨_, T.ofRestrict V, k ≫ v, inferInstance, ⟨⟨p, hp⟩, ofRestrict_base_apply ..⟩, by
    rw [Category.assoc, he, ← Category.assoc, hk, Category.assoc, hl]⟩

theorem factors_push (l : T ⟶ Z) [PreAdicSpace.IsOpenImmersion l.hom] (hl : l ≫ g = t)
    {p : T.obj} (h : p ∈ factors f t) : l.hom.base p ∈ factors f g := by
  obtain ⟨U, u, v, hu, ⟨z, rfl⟩, he⟩ := h
  refine ⟨U, u ≫ l, v, ?_, ⟨z, PreAdicSpace.comp_base_apply ..⟩, by rw [Category.assoc, hl, he]⟩
  change PreAdicSpace.IsOpenImmersion (u.hom ≫ l.hom)
  infer_instance

end Local

variable {A B C D P : Chart} {Y : AdicSpace.{0}} {f : Y ⟶ A.XSpace}

theorem every_orbit {s : Hom B P} (hs : SingleOrbit s) (r : Hom A B)
    (hr : PreAdicSpace.IsOpenImmersion (map r)) (p q : P.X)
    (h : (map s ≫ map r).base p = (map s ≫ map r).base q)
    (hq : q ∈ factors f (morphism s ≫ morphism r)) :
    p ∈ factors f (morphism s ≫ morphism r) := by
  rw [PreAdicSpace.comp_base_apply, PreAdicSpace.comp_base_apply] at h
  obtain ⟨l, hl, he⟩ := hs p q ((map r).isOpenEmbedding.injective h)
  apply factors_pull (g := morphism s ≫ morphism r) l (by rw [← Category.assoc, hl])
  rwa [he]

theorem model_surjective {l : Hom A B} {g : C.X ⟶ A.X} (M : Model g l)
    (hl : PreAdicSpace.IsOpenImmersion (map l))
    (h : Set.range (map l).base ⊆ Set.range g.base) :
    Function.Surjective (map M.x).base := by
  intro z
  obtain ⟨p, hp⟩ := h (Set.mem_range_self z)
  obtain ⟨d, hd⟩ : p ∈ Set.range M.i.base := M.image.symm ▸
    (show g.base p ∈ Set.range (map l).base from ⟨z, hp.symm⟩)
  refine ⟨d, (map l).isOpenEmbedding.injective ?_⟩
  rw [← PreAdicSpace.comp_base_apply, ← M.comm, PreAdicSpace.comp_base_apply, hd, hp]

/-- Shrink a single-orbit finite étale chart over a rational neighbourhood
of the base point. The remaining ordinary open cover on its source refines
the given morphism. -/
theorem rational_orbit [IsStablyUniform A.R] {s : Hom B P} {r : Hom A B}
    (hr : PreAdicSpace.IsOpenImmersion (map r)) (hs : s.IsFiniteEtale)
    (ho : SingleOrbit s) {q : P.X} (hq : q ∈ factors f (morphism s ≫ morphism r)) :
    ∃ (D E : Chart) (l : Hom A D) (x : Hom D E) (V : Set A.Val),
      IsStablyUniform D.R ∧ Open l V ∧ V ∈ spaRationalFamily A.pair.plus ∧
      (map s ≫ map r).base q ∈ Set.range (map l).base ∧
      x.IsFiniteEtale ∧ Function.Surjective (map x).base ∧
      ∀ z, z ∈ factors f (morphism x ≫ morphism l) := by
  let g := map s ≫ map r
  let U := factors f (morphism s ≫ morphism r)
  have hg : IsOpenMap g.base := by
    change IsOpenMap (((map s) ≫ (map r)).base)
    rw [show ⇑(map s ≫ map r).base = (map r).base ∘ (map s).base from
      funext (PreAdicSpace.comp_base_apply _ _)]
    exact hr.base_open.isOpenMap.comp (open_finite hs)
  obtain ⟨D, l, V, st, hl, hV, hq', hle⟩ := choose_rational (A := A)
    (Set.mem_image_of_mem g.base hq) (hg _ (factors_open f _))
  have hr' : Open r (A.point.symm ⁻¹' Set.range (map r).base) := ⟨hr, by
    ext y
    simp only [Set.mem_preimage, Homeomorph.symm_apply_apply]⟩
  have hsub : V ⊆ A.point.symm ⁻¹' Set.range (map r).base := by
    intro y hy
    obtain ⟨p, -, hp⟩ := hle (show A.point.symm y ∈ Set.range (map l).base by
      rw [hl.image]; simpa using hy)
    exact ⟨(map s).base p, (PreAdicSpace.comp_base_apply _ _ _).symm.trans hp⟩
  let M : Model g r := ⟨P, s, hs, 𝟙 _, inferInstance, by
    ext p
    exact ⟨fun _ ↦ ⟨(map s).base p, (PreAdicSpace.comp_base_apply _ _ _).symm⟩,
      fun _ ↦ ⟨p, PreAdicSpace.id_base_apply _ _⟩⟩, Category.id_comp _⟩
  obtain ⟨N⟩ := M.refine hr' hl hsub hV
  refine ⟨D, N.source, l, N.x, V, st, hl, hV, hq', N.et,
    model_surjective N hl.immersion (hle.trans (Set.image_subset_range _ _)), ?_⟩
  intro z
  let j : N.source.XSpace ⟶ P.XSpace := ObjectProperty.homMk N.i
  apply factors_pull (g := morphism s ≫ morphism r) j (InducedCategory.hom_ext N.comm)
  have hz : g.base (N.i.base z) ∈ Set.range (map l).base := by
    rw [← PreAdicSpace.comp_base_apply, N.comm, PreAdicSpace.comp_base_apply]
    exact Set.mem_range_self _
  obtain ⟨p, hp, e⟩ := hle hz
  exact every_orbit ho r hr _ p e.symm hp

/-- Arbitrary étale neighbourhoods over a stably uniform affinoid refine
to a rational neighbourhood on the base followed by a finite étale
surjection and an ordinary open cover upstairs. -/
theorem dominance [IsStablyUniform A.R] (hf : AdicSpace.IsEtaleLocalDescription f)
    (y : Y.obj) :
    ∃ (D E : Chart) (l : Hom A D) (x : Hom D E) (V : Set A.Val),
      IsStablyUniform D.R ∧ Open l V ∧ V ∈ spaRationalFamily A.pair.plus ∧
      f.hom.base y ∈ Set.range (map l).base ∧
      x.IsFiniteEtale ∧ Function.Surjective (map x).base ∧
      ∀ z, z ∈ factors f (morphism x ≫ morphism l) := by
  obtain ⟨B, C, r, t, _, c, U, st, hr, -, ht, hy, hc, k, hk⟩ := etale_refinement hf y
  obtain ⟨P, s, hs, ho, W, u, v, w, hu, he, hw⟩ := orbit_refinement ht c
  have eq : map u ≫ map s = map v ≫ map t := by rw [← map_comp, ← map_comp, he]
  have hq : (map u).base w ∈ factors f (morphism s ≫ morphism r) := by
    have hc' : (map v).base w ∈ factors f (morphism t ≫ morphism r) :=
      ⟨_, C.XSpace.ofRestrict U, k, inferInstance,
      ⟨⟨c, hc⟩, (ofRestrict_base_apply C.XSpace U ⟨c, hc⟩).trans hw.symm⟩, hk⟩
    have h' : morphism u ≫ morphism s ≫ morphism r = morphism v ≫ morphism t ≫ morphism r := by
      rw [← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ morphism r) (InducedCategory.hom_ext eq)
    exact factors_push (morphism u) h' (factors_pull (morphism v) rfl hc')
  have he' : (map s ≫ map r).base ((map u).base w) = f.hom.base y := by
    rw [← PreAdicSpace.comp_base_apply, ← Category.assoc, eq, Category.assoc,
      PreAdicSpace.comp_base_apply, hw, hy]
  rw [← he']
  exact rational_orbit hr.immersion hs ho hq

end ScottishEighteen.Patch.Chart
end
