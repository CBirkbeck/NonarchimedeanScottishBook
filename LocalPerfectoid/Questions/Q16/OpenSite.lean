module

public import LocalPerfectoid.Questions.Q16.SupportCuts
public import TauCeti.RingTheory.Perfectoid.RationalLocalization.CharP

/-! # Pulling open covers back to affinoid perfectoid tests -/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Support.Perf

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.AdicSpace TauCeti.Perfectoid
open CategoryTheory TopologicalSpace

variable {p : ℕ} [Fact p.Prime]

theorem rational_neighbourhood (X : Aff p) (W : Opens X.space.obj)
    (x : X.space.obj) (hx : x ∈ W) :
    ∃ (Y : Aff p) (g : Y ⟶ X), IsOpen (Set.range
      (show Y.space ⟶ X.space from g).hom.base) ∧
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
  refine ⟨Y, comapOfPair hS hB φ, ?_⟩
  have he := range_comapOfPair_toCompletionLocHom P S hP F s L hden hS hB
  erw [he]
  refine ⟨(spaBasicOpen S.plus F s).isOpen.preimage (affPoints X).continuous, hxO, ?_⟩
  intro z hz'
  have he : (affPoints X).symm (affPoints X z) ∈ W := hOV hz'
  rwa [Homeomorph.symm_apply_apply] at he

theorem local_cover (X : Aff p) (s : Sieve X)
    (h : ∀ x : X.space.obj, ∃ W : Opens X.space.obj, x ∈ W ∧
      ∀ Y : Aff p, ∀ g : Y ⟶ X, Set.range (show Y.space ⟶ X.space from g).hom.base ⊆
        (W : Set X.space.obj) → s g) : Site.finiteCover (underlying p) s := by
  have H (x : X.space.obj) : ∃ (Y : Aff p) (g : Y ⟶ X),
      IsOpen (Set.range (show Y.space ⟶ X.space from g).hom.base) ∧
      x ∈ Set.range (show Y.space ⟶ X.space from g).hom.base ∧ s g := by
    obtain ⟨W, hx, hW⟩ := h x
    obtain ⟨Y, g, ho, hm, hg⟩ := rational_neighbourhood X W x hx
    exact ⟨Y, g, ho, hm, hW Y g hg⟩
  choose Y g ho hm hg using H
  let U (x : X.space.obj) := Set.range (show (Y x).space ⟶ X.space from g x).hom.base
  have : CompactSpace X.space.obj := (affPoints X).symm.compactSpace
  obtain ⟨A, hA⟩ := isCompact_univ.elim_finite_subcover U ho
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hm x⟩)
  refine ⟨A, inferInstance, fun i ↦ Y i, fun i ↦ g i, fun i ↦ hg i, ?_⟩
  intro z
  obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (hA (Set.mem_univ z))
  obtain ⟨hi, hy⟩ := Set.mem_iUnion.mp hx
  exact ⟨⟨x, hi⟩, hy⟩

end ScottishSixteen.Support.Perf
end
