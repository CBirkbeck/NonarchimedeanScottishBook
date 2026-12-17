module

public import LocalPerfectoid.Questions.Q16.ProSite

/-! # Descent along open covers in the pro-étale topology -/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Support.Perf

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.AdicSpace TauCeti.Perfectoid
open CategoryTheory TopologicalSpace

variable {p : ℕ} [Fact p.Prime]

theorem rational_immersion (X : Aff p) (W : Opens X.space.obj)
    (x : X.space.obj) (hx : x ∈ W) :
    ∃ (Y : Aff p) (g : Y ⟶ X), PreAdicSpace.IsOpenImmersion ((Perf.forget p).map g).hom ∧
      x ∈ Set.range (show Y.space ⟶ X.space from g).hom.base ∧
      Set.range (show Y.space ⟶ X.space from g).hom.base ⊆ (W : Set X.space.obj) := by
  let S := X.integral
  let hS := X.sheafy
  let V : Opens (spa S.plus) := ⟨(affPoints X).symm ⁻¹' (W : Set X.space.obj),
    W.isOpen.preimage (affPoints X).symm.continuous⟩
  have hx' : affPoints X x ∈ V := by
    change (affPoints X).symm (affPoints X x) ∈ W
    rwa [Homeomorph.symm_apply_apply]
  obtain ⟨O, hO, hxO, hOV⟩ := Opens.isBasis_iff_nbhd.mp (isBasis_spaRationalOpens S.plus) hx'
  obtain ⟨F, s, hF, rfl⟩ := mem_spaRationalOpens_iff_exists_spaBasicOpen.mp hO
  obtain ⟨P, hP, _⟩ := hS.exists_compatible_isSheaf
  let L := Localization.Away s
  have hden := P.hasDenominatorPower_of_isOpen_span F s L hF
  let _ := P.locUniformSpace F s L hden
  have _ := P.isUniformAddGroup_locUniformSpace F s L hden
  have _ := P.isTopologicalRing_locUniformSpace F s L hden
  have _ := P.isTateRing_completion_locTopology_of_isTateRing F s L hden
  have _ := perfect_of_zero X
  have _ := P.isPerfectoidTateRing_completion_locTopology F s L hden X.zero
  let B := P.rationalLocalizationPair S hP F s L hden
  have hB := isSheafyForEveryPresentation_rationalLocalizationPair P S hP F s L hden hF hS
  let φ := P.toCompletionLocHom S hP F s L hden
  have hz : (p : UniformSpace.Completion L) = 0 := by
    rw [← map_natCast φ.toRingHom, X.zero, map_zero]
  let Y : Aff p := { R := UniformSpace.Completion L, zero := hz, integral := B, sheafy := hB }
  refine ⟨Y, comapOfPair hS hB φ,
    isOpenImmersion_comapOfPair_toCompletionLocHom P S hP F s L hden hF hS hB, ?_⟩
  have he := range_comapOfPair_toCompletionLocHom P S hP F s L hden hS hB
  erw [he]
  refine ⟨hxO, ?_⟩
  intro z hz'
  have he : (affPoints X).symm (affPoints X z) ∈ W := hOV hz'
  rwa [Homeomorph.symm_apply_apply] at he

theorem pro_local_cover (X : Aff p) (s : Sieve X)
    (h : ∀ x : X.space.obj, ∃ W : Opens X.space.obj, x ∈ W ∧
      ∀ Y : Aff p, ∀ g : Y ⟶ X, Set.range (show Y.space ⟶ X.space from g).hom.base ⊆
        (W : Set X.space.obj) → s g) : s ∈ proTopology p X := by
  have H (x : X.space.obj) : ∃ (Y : Aff p) (g : Y ⟶ X),
      PreAdicSpace.IsOpenImmersion ((Perf.forget p).map g).hom ∧
      x ∈ Set.range (show Y.space ⟶ X.space from g).hom.base ∧ s g := by
    obtain ⟨W, hx, hW⟩ := h x
    obtain ⟨Y, g, ho, hm, hg⟩ := rational_immersion X W x hx
    exact ⟨Y, g, ho, hm, hW Y g hg⟩
  choose Y g ho hm hg using H
  let U (x : X.space.obj) := Set.range (show (Y x).space ⟶ X.space from g x).hom.base
  have : CompactSpace X.space.obj := (affPoints X).symm.compactSpace
  have ho' (x) : IsOpen (U x) := ((Perf.forget p).map (g x)).hom.isOpenEmbedding.isOpen_range
  obtain ⟨A, hA⟩ := isCompact_univ.elim_finite_subcover U ho'
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hm x⟩)
  apply (proTopology p).superset_covering (S := Sieve.ofArrows _ (fun i : A ↦ g i))
  · rintro Z h ⟨_, k, _, ⟨i⟩, rfl⟩
    exact s.downward_closed (hg i) _
  apply pro_cover
  · intro i
    have := ho (i : X.space.obj)
    exact (presented_open _).pro
  intro z
  obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (hA (Set.mem_univ z))
  obtain ⟨hi, hy⟩ := Set.mem_iUnion.mp hx
  exact ⟨⟨x, hi⟩, hy⟩

open TauCeti.PreAdicSpace.IsOpenImmersion Opposite
variable (p)
variable {X U V Z : AdicSpace.{0}} {a : Z ⟶ U} {b : Z ⟶ V} {i : U ⟶ X} {j : V ⟶ X}

theorem pro_open_pushout (sq : IsPullback a b i j)
    [TauCeti.PreAdicSpace.IsOpenImmersion i.hom] [TauCeti.PreAdicSpace.IsOpenImmersion j.hom]
    (hc : ∀ x : X.obj, x ∈ Set.range i.hom.base ∨ x ∈ Set.range j.hom.base) :
    IsPushout ((pSpace p).map a) ((pSpace p).map b) ((pSpace p).map i) ((pSpace p).map j) := by
  have h := sq.map (tests p)
  let H := IsPushout.of_hasPushout ((tests p).map a) ((tests p).map b)
  let f := H.desc _ _ h.w
  have hm : Mono f := H.desc_mono_of_isPullback h
  have h₁ : Presheaf.IsLocallyInjective (proTopology p) f :=
    Presheaf.isLocallyInjective_of_injective _ f (fun Y ↦ injective_of_mono (f.app Y))
  have h₂ : Presheaf.IsLocallySurjective (proTopology p) f := by
    constructor
    intro A t
    apply pro_local_cover
    intro x
    let u := t.down
    rcases hc (u.hom.base x) with hx | hx
    · exact local_section p f _ (H.inl_desc _ _ h.w) u x hx
    · exact local_section p f _ (H.inr_desc _ _ h.w) u x hx
  let L := Site.sheaf (proTopology p)
  have : IsIso (L.map f) := ((proTopology p).W_iff f).mp ((proTopology p).W_of_isLocallyBijective f)
  refine (H.map L).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (asIso (L.map f))
    (by simp; rfl) (by simp; rfl) ?_ ?_
  · rw [asIso_hom, ← L.map_comp, Iso.refl_hom, Category.id_comp]
    exact congrArg L.map (H.inl_desc _ _ h.w)
  · rw [asIso_hom, ← L.map_comp, Iso.refl_hom, Category.id_comp]
    exact congrArg L.map (H.inr_desc _ _ h.w)

theorem pro_space_ext {Y : Sheaf (proTopology p) (Type 1)}
    (u v : (pSpace p).obj X ⟶ Y)
    (h : ∀ (W : Aff p) (g : W.space ⟶ X), (pSpace p).map g ≫ u = (pSpace p).map g ≫ v) :
    u = v := by
  let adj := sheafificationAdjunction (proTopology p) (Type 1)
  apply (adj.homEquiv _ _).injective
  ext W x
  let g := x.down
  have he := congrArg (adj.homEquiv ((tests p).obj W.unop.space) Y) (h W.unop g)
  change adj.homEquiv _ _ ((presheafToSheaf (proTopology p) (Type 1)).map ((tests p).map g) ≫ u) =
    adj.homEquiv _ _ ((presheafToSheaf (proTopology p) (Type 1)).map ((tests p).map g) ≫ v) at he
  rw [adj.homEquiv_naturality_left, adj.homEquiv_naturality_left] at he
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app he W)
    (show ((tests p).obj W.unop.space).obj W from ⟨𝟙 W.unop.space⟩)
  change (adj.homEquiv _ _ u).app W ⟨𝟙 _ ≫ g⟩ = (adj.homEquiv _ _ v).app W ⟨𝟙 _ ≫ g⟩ at e
  rwa [Category.id_comp] at e

end ScottishSixteen.Support.Perf
end
