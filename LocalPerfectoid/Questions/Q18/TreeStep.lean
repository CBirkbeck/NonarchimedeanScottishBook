module

public import LocalPerfectoid.Questions.Q18.Cross

/-! # Gluing representing models over one Laurent cut -/

@[expose] public section
noncomputable section

namespace ScottishEighteen.Affinoid.Site

open CategoryTheory Opposite TauCeti TauCeti.Huber TauCeti.AdicSpace
open TauCeti.ValuationSpectrum TopologicalSpace Patch
open Chart (Hom Open map morphism point_map map_comp)

variable {R : Type} [CommRing R] [UniformSpace R] [IsTopologicalRing R]
    [IsTateRing R] [IsStablyUniform R] {S : Pair R}
    {A B C D J K Z : Chart} {f : A.XSpace ⟶ overBase S}
    {P : (Etale S)ᵒᵖ ⥤ Type} {V W : Set A.Val} {l : Hom A B} {r : Hom A C}

theorem image_iff {u : Hom K Z} {g : Hom A K} :
    Set.range (map u).base = (map g).base ⁻¹' (A.point ⁻¹' V) ↔
    Set.range (map u).base = K.point ⁻¹' (g.spaComap ⁻¹' V) := by
  rw [show (map g).base ⁻¹' (A.point ⁻¹' V) = K.point ⁻¹' (g.spaComap ⁻¹' V) by
    ext p; simp only [Set.mem_preimage, point_map]]

theorem etale_binary {a : J.XSpace ⟶ overBase S}
    {b : B.XSpace ⟶ J.XSpace} {c : C.XSpace ⟶ J.XSpace}
    [PreAdicSpace.IsOpenImmersion b.hom] [PreAdicSpace.IsOpenImmersion c.hom]
    (h : Set.range b.hom.base ∪ Set.range c.hom.base = Set.univ)
    (hb : IsEtaleLocalDescription (b ≫ a)) (hc : IsEtaleLocalDescription (c ≫ a)) :
    IsEtaleLocalDescription a := by
  let Y : Bool → AdicSpace.{0} := fun i ↦ cond i B.XSpace C.XSpace
  let i : ∀ z, Y z ⟶ J.XSpace := Bool.rec c b
  have hi : ∀ z, PreAdicSpace.IsOpenImmersion (i z).hom := by
    rintro (_ | _)
    · exact inferInstanceAs (PreAdicSpace.IsOpenImmersion c.hom)
    · exact inferInstanceAs (PreAdicSpace.IsOpenImmersion b.hom)
  refine @IsEtaleLocalDescription.of_jointly_surjective _ _ a hb.isAnalytic_target Bool Y i hi ?_ ?_
  · intro z
    have hz : z ∈ Set.range b.hom.base ∪ Set.range c.hom.base := by rw [h]; trivial
    exact hz.elim (fun h ↦ ⟨true, h⟩) (fun h ↦ ⟨false, h⟩)
  · rintro (_ | _)
    · exact hc
    · exact hb

variable (hf : IsEtaleLocalDescription f)

abbrev arrow {Y : Chart} {g : Y.XSpace ⟶ overBase S}
    (hg : IsEtaleLocalDescription g) {X : Chart} {k : X.XSpace ⟶ overBase S}
    (hk : IsEtaleLocalDescription k) (a : Hom X Y) (he : morphism a ≫ k = g) :
    object hg ⟶ object hk := over (morphism a) he

abbrev restrict {Y : Chart} (a : Hom A Y) (h : PreAdicSpace.IsOpenImmersion (map a)) :=
  hf.isOpenImmersion_comp (morphism a)

abbrev Model.π (M : Model P hf) : object M.et ⟶ object hf := arrow M.et hf M.s rfl

theorem range_pull {g : Hom A K} {u : Hom K Z} (hl : Open l V)
    (hu : Open u (g.spaComap ⁻¹' V)) :
    Set.range (map u).base = (map g).base ⁻¹' Set.range (map l).base := by
  rw [hl.image]
  exact image_iff.mpr hu.image

theorem overlap (hl : Open l V) (hr : Open r W)
    (hV : V ∈ spaRationalFamily A.pair.plus) (hW : W ∈ spaRationalFamily A.pair.plus)
    (M : Model P (restrict hf l hl.immersion))
    (N : Model P (restrict hf r hr.immersion)) :
    ∃ (Z : Chart) (u : Hom M.Y Z) (v : Hom N.Y Z)
      (hu : Open u ((M.s.comp l).spaComap ⁻¹' W)),
      Open v ((N.s.comp r).spaComap ⁻¹' V) ∧ u.comp (M.s.comp l) = v.comp (N.s.comp r) ∧
      ∃ w : object (restrict M.et u hu.immersion) ⟶ object N.et,
        (adic w).hom = map v ∧ P.map w.op N.x =
          P.map (arrow (restrict M.et u hu.immersion) M.et u rfl).op M.x := by
  let a := arrow (restrict hf l hl.immersion) hf l rfl
  let b := arrow (restrict hf r hr.immersion) hf r rfl
  have : Imm a := hl.immersion
  have : Imm b := hr.immersion
  let m := M.π _ ≫ a
  let n := N.π _ ≫ b
  have hm : Set.range (base m) ⊆ Set.range (base a) := by
    rintro _ ⟨z, rfl⟩
    exact ⟨base (M.π _) z, (base_apply _ _ _).symm⟩
  have hn : Set.range (base n) ⊆ Set.range (base b) := by
    rintro _ ⟨z, rfl⟩
    exact ⟨base (N.π _) z, (base_apply _ _ _).symm⟩
  obtain ⟨Z, u, hu, -, -⟩ := Chart.rational
    ((M.s.comp l).spaComap_preimage_mem_spaRationalFamily_of_isTateRing hW)
  obtain ⟨K, v, hv, -, -⟩ := Chart.rational
    ((N.s.comp r).spaComap_preimage_mem_spaRationalFamily_of_isTateRing hV)
  let i := arrow (restrict M.et u hu.immersion) M.et u rfl
  let j := arrow (restrict N.et v hv.immersion) N.et v rfl
  have : Imm i := hu.immersion
  have : Imm j := hv.immersion
  have hi := range_pull hr hu
  have hj := range_pull hl hv
  rw [map_comp] at hi hj
  obtain ⟨w, hw, hw', he, he'⟩ := cross M.universal.on_target N.universal.on_target hm hn
    (u := i) (v := j) hi hj
  obtain ⟨k, hk⟩ := Chart.full (A := N.Y) (B := Z) (adic w).hom
  refine ⟨Z, u, k, hu, ⟨by rw [hk]; exact hw, image_iff.mp ?_⟩, Chart.faithful ?_, w, hk.symm, he'⟩
  · rw [hk, map_comp, ← hl.image]
    exact hw'
  · rw [map_comp, map_comp, map_comp, map_comp, hk]
    exact congrArg (fun t ↦ (adic t).hom) he.symm

theorem step [IsStablyUniform A.R] (hp : Presieve.IsSheaf (etaleSite S) P)
    (hl : Open l V) (hr : Open r W)
    (hV : V ∈ spaRationalFamily A.pair.plus) (hW : W ∈ spaRationalFamily A.pair.plus)
    (hc : V ∪ W = Set.univ) {p : Hom B D} {q : Hom C D} (H : Square l r p q V W)
    (M : Model P (restrict hf l hl.immersion))
    (N : Model P (restrict hf r hr.immersion)) : Nonempty (Model P hf) := by
  obtain ⟨Z, u, v, hu, hv, e, w, hw, hw'⟩ := overlap hf hl hr hV hW M N
  obtain ⟨J, a, b, c, ha, hb, hc', hb', hc'', hbc⟩ := Chart.join H hV hW M.fin N.fin hu hv e
  have hJ := Chart.intersection hc'' (show Open u ((b.comp a).spaComap ⁻¹' W) from hb ▸ hu) hbc
  have hj := Chart.covers hb' hc'' hc
  have eb : morphism b ≫ morphism a ≫ f = morphism M.s ≫ morphism l ≫ f := by
    rw [← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ f) (InducedCategory.hom_ext (show map b ≫ map a = map M.s ≫ map l by
      rw [← map_comp, ← map_comp, hb]))
  have ec : morphism c ≫ morphism a ≫ f = morphism N.s ≫ morphism r ≫ f := by
    rw [← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ f) (InducedCategory.hom_ext (show map c ≫ map a = map N.s ≫ map r by
      rw [← map_comp, ← map_comp, hc']))
  have ht : IsEtaleLocalDescription (morphism a ≫ f) :=
    @etale_binary _ _ _ _ _ _ _ _ _ _ _ (morphism b) (morphism c) hb'.immersion hc''.immersion
      hj (eb.symm ▸ M.et) (ec.symm ▸ N.et)
  let i := arrow M.et ht b eb
  let j := arrow N.et ht c ec
  let t := arrow ht hf a rfl
  let d := arrow (restrict M.et u hu.immersion) M.et u rfl
  let l' := arrow (restrict hf l hl.immersion) hf l rfl
  let r' := arrow (restrict hf r hr.immersion) hf r rfl
  have : Imm d := hu.immersion
  have : Imm i := hb'.immersion
  have : Imm j := hc''.immersion
  have : Imm l' := hl.immersion
  have : Imm r' := hr.immersion
  have hj' : Overlap (adic i).hom (adic j).hom (adic d).hom (adic w).hom := by
    rw [hw]
    exact hJ
  obtain ⟨z, hz, hz'⟩ := glue_sections hp (i := i) (j := j) (x := M.x) (y := N.x)
    hj' hj hw'.symm
  refine ⟨⟨J, a, ha, ht, z, LocallyUniversal.global ?_ hp⟩⟩
  have ht₁ : i ≫ t = M.π _ ≫ l' := over_ext
    (show map b ≫ map a = map M.s ≫ map l by rw [← map_comp, ← map_comp, hb])
  have ht₂ : j ≫ t = N.π _ ≫ r' := over_ext
    (show map c ≫ map a = map N.s ≫ map r by rw [← map_comp, ← map_comp, hc'])
  have h₁ : On t P z (Set.range (base l')) :=
    on_range (i := i) ht₁ (range_pull hl hb') (by rw [hz]; exact M.universal)
  have h₂ : On t P z (Set.range (base r')) :=
    on_range (i := j) ht₂ (range_pull hr hc'') (by rw [hz']; exact N.universal)
  intro y
  have hy : y ∈ Set.range (base l') ∪ Set.range (base r') := by
    change y ∈ Set.range (map l).base ∪ Set.range (map r).base
    rw [hl.image, hr.image, ← Set.preimage_union, hc, Set.preimage_univ]
    trivial
  exact hy.elim (fun k ↦ ⟨⟨_, hl.immersion.base_open.isOpen_range⟩, k, h₁⟩)
    (fun k ↦ ⟨⟨_, hr.immersion.base_open.isOpen_range⟩, k, h₂⟩)

end ScottishEighteen.Affinoid.Site
end
