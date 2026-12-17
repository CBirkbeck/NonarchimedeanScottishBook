module

public import LocalPerfectoid.Questions.Q18.LaurentSquare
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.MorphismSpectral
public import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.Finite.Etale
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.GlueMorphisms
public import LocalPerfectoid.Questions.Q09.LaurentTree

/-! # Affinoid charts and their rational opens -/

@[expose] public section
noncomputable section

namespace ScottishEighteen.Patch

open TauCeti TauCeti.Huber TauCeti.AdicSpace TauCeti.ValuationSpectrum
open CategoryTheory UniformSpace

/-- Complete Hausdorff sheafy Tate pairs. The stable uniformity condition
will only be used on the base and its rational localizations. -/
structure Chart where
  R : Type
  [ring : CommRing R]
  [uniform : UniformSpace R]
  [uadd : IsUniformAddGroup R]
  [top : IsTopologicalRing R]
  [tate : IsTateRing R]
  [comp : CompleteSpace R]
  [sep : T2Space R]
  pair : Pair R
  sheaf : IsSheafyForEveryPresentation pair.plus

namespace Chart

attribute [instance] ring uniform uadd top tate comp sep

abbrev Val (A : Chart) := ↥(spa A.pair.plus)
abbrev X (A : Chart) := (ofPair A.pair A.sheaf).obj
abbrev point (A : Chart) := ofPairHomeomorph A.pair A.sheaf
abbrev Hom (A B : Chart) := A.pair.Hom B.pair

variable {A B C : Chart}

abbrev map (f : Hom A B) := (comapOfPair A.sheaf B.sheaf f).hom

theorem map_id (A : Chart) : map (Pair.Hom.id A.pair) = 𝟙 A.X := by
  rw [map, comapOfPair_id]
  rfl

theorem map_comp (g : Hom B C) (f : Hom A B) : map (g.comp f) = map g ≫ map f := by
  rw [map, comapOfPair_comp A.sheaf B.sheaf C.sheaf]
  rfl

theorem point_map (f : Hom A B) (x : B.X) :
    A.point ((map f).base x) = f.spaComap (B.point x) :=
  ofPairHomeomorph_comapOfPair_apply _ _ _ _

theorem full (g : B.X ⟶ A.X) : ∃ f : Hom A B, map f = g := by
  let g' : ofPair B.pair B.sheaf ⟶ ofPair A.pair A.sheaf := ObjectProperty.homMk g
  exact ⟨ofPairHomEquiv A.sheaf B.sheaf g',
    congrArg (fun h ↦ h.hom) (comapOfPair_ofPairHomEquiv _ _ g')⟩

theorem faithful {f g : Hom A B} (h : map f = map g) : f = g := by
  have h' : comapOfPair A.sheaf B.sheaf f = comapOfPair A.sheaf B.sheaf g :=
    InducedCategory.hom_ext h
  simpa only [ofPairHomEquiv_comapOfPair] using congrArg (ofPairHomEquiv A.sheaf B.sheaf) h'

theorem range_map (f : Hom A B) :
    Set.range (map f).base = A.point ⁻¹' Set.range f.spaComap := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨B.point y, (point_map f y).symm⟩
  · rintro ⟨y, hy⟩
    obtain ⟨z, rfl⟩ := B.point.surjective y
    exact ⟨z, A.point.injective ((point_map f z).trans hy)⟩

/-- A pair map inducing an open immersion of adic spaces onto a specified subset. -/
structure Open (f : Hom A B) (V : Set A.Val) : Prop where
  immersion : PreAdicSpace.IsOpenImmersion (map f)
  image : Set.range (map f).base = A.point ⁻¹' V

/-- Every rational open of an actual affinoid adic space has a representing
pair whose map is an open immersion of the specified image. -/
theorem rational {V : Set A.Val} (hV : V ∈ spaRationalFamily A.pair.plus) :
    ∃ (B : Chart) (f : Hom A B), Open f V ∧ Represents f V ∧
      (IsStablyUniform A.R → IsStablyUniform B.R) := by
  obtain ⟨T, s, hT, rfl⟩ := mem_spaRationalFamily_iff.mp hV
  obtain ⟨P, hP, -⟩ := A.sheaf.exists_compatible_isSheaf
  let L := Localization.Away s
  let h := P.hasDenominatorPower_of_isOpen_span T s L hT
  let _ := P.locUniformSpace T s L h
  have _ := P.isUniformAddGroup_locUniformSpace T s L h
  have _ := P.isTopologicalRing_locUniformSpace T s L h
  have _ := P.isTateRing_completion_locTopology_of_isTateRing T s L h
  let U := P.rationalLocalizationPair A.pair hP T s L h
  have hu := isSheafyForEveryPresentation_rationalLocalizationPair P A.pair hP T s L h hT A.sheaf
  let B : Chart := ⟨Completion L, U, hu⟩
  let f : Hom A B := P.toCompletionLocHom A.pair hP T s L h
  refine ⟨B, f, ⟨isOpenImmersion_comapOfPair_toCompletionLocHom P A.pair hP T s L h hT A.sheaf hu,
    ?_⟩, rational_represents P A.pair hP T s L h, ?_⟩
  · refine (range_comapOfPair_toCompletionLocHom P A.pair hP T s L h A.sheaf hu).trans ?_
    ext x
    exact mem_spaBasicOpen
  · intro hA
    exact P.isStablyUniform_completion_locTopology T s L h hT

variable {V : Set A.Val} {f : Hom A B} {g : Hom A C}

theorem Open.images (h : Open f V) (y : B.Val) : f.spaComap y ∈ V := by
  obtain ⟨x, rfl⟩ := B.point.surjective y
  rw [← point_map]
  exact show (map f).base x ∈ A.point ⁻¹' V from
    h.image ▸ Set.mem_range_self _

theorem Open.lift (h : Open f V) (hg : ∀ y, g.spaComap y ∈ V) :
    ∃! k : Hom B C, k.comp f = g := by
  have := h.immersion
  have hr : Set.range (map g).base ⊆ Set.range (map f).base := by
    rw [h.image]
    rintro _ ⟨x, rfl⟩
    rw [Set.mem_preimage, point_map]
    exact hg _
  obtain ⟨k, hk⟩ := full (PreAdicSpace.IsOpenImmersion.lift _ _ hr)
  have hk' : k.comp f = g := faithful (by
    rw [map_comp, hk, PreAdicSpace.IsOpenImmersion.lift_fac])
  refine ⟨k, hk', fun j hj ↦ faithful ?_⟩
  change j.comp f = g at hj
  rw [← cancel_mono (map f), ← map_comp, ← map_comp, hj, hk']

theorem Open.represents (hf : Open f V) (hV : V ∈ spaRationalFamily A.pair.plus) :
    Represents f V := by
  obtain ⟨C, g, hg, hg', -⟩ := rational hV
  obtain ⟨a, ha, ha'⟩ := hf.lift (g := g) hg.images
  obtain ⟨b, hb, hb'⟩ := hg.lift (g := f) hf.images
  change a.comp f = g at ha
  change b.comp g = f at hb
  have hba : b.comp a = Pair.Hom.id B.pair :=
    (hf.lift (g := f) hf.images).unique
      (by rw [Pair.Hom.comp_assoc, ha, hb]) (Pair.Hom.id_comp _)
  refine ⟨hf.images, ?_⟩
  intro L _ _ _ _ _ _ _ Z u hu
  obtain ⟨v, hv, hv'⟩ := hg'.lift L Z u hu
  change v.comp g = u at hv
  refine ⟨v.comp a, by
    change (v.comp a).comp f = u; rw [Pair.Hom.comp_assoc, ha, hv], fun w hw ↦ ?_⟩
  change w.comp f = u at hw
  have e : w.comp b = v := hv' _ (by
    change (w.comp b).comp g = u
    rw [Pair.Hom.comp_assoc, hb, hw])
  rw [← e, Pair.Hom.comp_assoc, hba, Pair.Hom.comp_id]

theorem open_of_represents (hf : Represents f V) (hV : V ∈ spaRationalFamily A.pair.plus) :
    Open f V := by
  obtain ⟨C, g, hg, hg', -⟩ := rational hV
  obtain ⟨a, ha, _⟩ := hf.lift _ C.pair g hg'.image
  obtain ⟨b, hb, _⟩ := hg'.lift _ B.pair f hf.image
  change a.comp f = g at ha
  change b.comp g = f at hb
  have hba : b.comp a = Pair.Hom.id B.pair :=
    (hf.lift _ B.pair f hf.image).unique
      (by rw [Pair.Hom.comp_assoc, ha, hb]) (Pair.Hom.id_comp _)
  have hab : a.comp b = Pair.Hom.id C.pair :=
    (hg'.lift _ C.pair g hg'.image).unique
      (by rw [Pair.Hom.comp_assoc, hb, ha]) (Pair.Hom.id_comp _)
  have : IsIso (map b) := ⟨map a, by rw [← map_comp, hba, map_id], by rw [← map_comp, hab, map_id]⟩
  have := hg.immersion
  constructor
  · rw [← hb, map_comp]; infer_instance
  · apply Set.Subset.antisymm
    · rintro _ ⟨x, rfl⟩
      rw [Set.mem_preimage, point_map]
      exact hf.image _
    · rw [← hg.image, ← ha, map_comp]
      rintro _ ⟨x, rfl⟩
      exact ⟨(map a).base x, (PreAdicSpace.comp_base_apply _ _ _).symm⟩

theorem Open.relative {V' : Set A.Val} (hf : Open f V) (hg : Open g V') (hs : V' ⊆ V) :
    ∃ k : Hom B C, k.comp f = g ∧ Open k (f.spaComap ⁻¹' V') := by
  have := hf.immersion
  have := hg.immersion
  have hr : Set.range (map g).base ⊆ Set.range (map f).base := by
    rw [hf.image, hg.image]
    exact Set.preimage_mono hs
  obtain ⟨k, hk⟩ := full (PreAdicSpace.IsOpenImmersion.lift _ _ hr)
  have he : map k ≫ map f = map g := by rw [hk, PreAdicSpace.IsOpenImmersion.lift_fac]
  have he' (x : C.X) : (map f).base ((map k).base x) = (map g).base x := by
    rw [← PreAdicSpace.comp_base_apply, he]
  refine ⟨k, faithful (by rw [map_comp, he]), ⟨by rw [hk]; infer_instance, ?_⟩⟩
  ext y
  rw [Set.mem_preimage, Set.mem_preimage, ← point_map]
  change y ∈ Set.range _ ↔ (map f).base y ∈ A.point ⁻¹' V'
  rw [← hg.image]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x, (he' x).symm⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, (map f).isOpenEmbedding.injective ((he' x).trans hx)⟩

theorem Open.cancel (hf : Open f V) {a b : Hom B C} (h : a.comp f = b.comp f) : a = b := by
  have := hf.immersion
  apply faithful
  rw [← cancel_mono (map f), ← map_comp, ← map_comp, h]

end Chart

end ScottishEighteen.Patch
end
