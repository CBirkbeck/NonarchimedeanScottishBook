module
public import LocalPerfectoid.Questions.Q25.ShrinkFinite
import TauCeti.RingTheory.Huber.TopologicallyFiniteType.Adic
public import LocalPerfectoid.Questions.Q25.LocFinite
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Affinoid.Complete.Open
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.LocallyTate

/-! # Finite squares of Tate charts from finite squares of Huber charts -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace UniformSpace
open Huber.PairOfDefinition CompleteAffinoidOpen Descent

set_option maxHeartbeats 3300000

variable {X Y : PreAdicSpace.{0}}

private def tate_chart (a : CompleteAffinoidOpen Y) (ht : IsTateRing a.Ring) :
    AffineOpen Y where
  B := a.Ring
  S := a.pair
  hS := a.isSheafyForEveryPresentation
  Q := a.pairOfDefinition
  hQ := a.le_plus
  j := a.hom
  hj := a.isOpenImmersion

private theorem finite_of_square (f : X ⟶ Y)
    (a : CompleteAffinoidOpen Y) (b : CompleteAffinoidOpen X)
    (φ : a.pair.Hom b.pair) (hf : φ.IsFinite)
    (hc : a.pairComap b φ ≫ a.hom = b.hom ≫ f)
    (hr : f.base ⁻¹' Set.range a.hom.base ⊆ Set.range b.hom.base)
    (ha : IsTateRing a.Ring) (hb : IsTateRing b.Ring) :
    FiniteOn f (tate_chart a ha) := by
  refine ⟨tate_chart b hb,a.pairComap b φ,Set.Subset.antisymm ?_ hr,hc,?_⟩
  · rintro _ ⟨x,rfl⟩
    exact ⟨(a.pairComap b φ).base x,congrArg (fun m ↦ m.base x) hc⟩
  · unfold AffineOpen.pull tate_chart
    dsimp only [pairComap]
    rw [presentationLimitHomPairHom_presentationLimitPreAdicSpacePairComap]
    exact hf

open scoped Classical in
private theorem finite_preimage (f : X ⟶ Y)
    (a : CompleteAffinoidOpen Y) (b : CompleteAffinoidOpen X)
    (φ : a.pair.Hom b.pair)
    (hc : a.pairComap b φ ≫ a.hom = b.hom ≫ f)
    (hr : f.base ⁻¹' Set.range a.hom.base ⊆ Set.range b.hom.base)
    (T : Finset a.Ring) (s : a.Ring) :
    f.base ⁻¹' (a.hom.base '' (spaBasicOpen a.pair.plus T s : Set (spa a.pair.plus))) ⊆
      b.hom.base '' (spaBasicOpen b.pair.plus (T.image φ.toRingHom) (φ.toRingHom s) :
        Set (spa b.pair.plus)) := by
  rintro x ⟨y,hy,he⟩
  obtain ⟨z,rfl⟩ := hr (show x ∈ f.base ⁻¹' Set.range a.hom.base from ⟨y,he⟩)
  refine ⟨z,?_,rfl⟩
  have h := a.hom.isOpenEmbedding.injective
    (show a.hom.base y = a.hom.base ((a.pairComap b φ).base z) from
      he.trans (congrArg (fun m ↦ m.base z) hc.symm))
  change (z : spa b.pair.plus) ∈ spaBasicOpen b.pair.plus (T.image φ.toRingHom) (φ.toRingHom s)
  rw [←map_spaComapTopHom_obj_spaBasicOpen _ φ.continuous_toRingHom φ.map_mem_plus]
  rw [h] at hy
  have hhy : ((a.pairComap b φ).base z : spa a.pair.plus) =
      spaComapTopHom φ.toRingHom φ.continuous_toRingHom φ.map_mem_plus z :=
    congrArg (fun m ↦ m z) (presentationLimitPreAdicSpacePairComap_base
      a.pairOfDefinition b.pairOfDefinition a.le_plus b.le_plus b.isSheaf φ)
  change spaComapTopHom φ.toRingHom φ.continuous_toRingHom φ.map_mem_plus z ∈
    spaBasicOpen a.pair.plus T s
  rw [←hhy]
  exact hy

/-- Shrink both Huber charts simultaneously to obtain a finite morphism
of Tate charts. We can start with non-Tate charts when the denominator
is topologically nilpotent. -/
theorem finite_restrict (f : X ⟶ Y)
    (a : CompleteAffinoidOpen Y) (b : CompleteAffinoidOpen X)
    (φ : a.pair.Hom b.pair) (hf : φ.IsFinite)
    (hc : a.pairComap b φ ≫ a.hom = b.hom ≫ f)
    (hr : f.base ⁻¹' Set.range a.hom.base ⊆ Set.range b.hom.base)
    (T : Finset a.Ring) (s : a.Ring) (ht : IsOpen (Ideal.span (T : Set a.Ring) : Set a.Ring))
    (hs : IsTopologicallyNilpotent s ∨ (IsTateRing a.Ring ∧ IsTateRing b.Ring)) :
    ∃ u : AffineOpen Y,
      Set.range u.j.base = a.hom.base '' (spaBasicOpen a.pair.plus T s : Set (spa a.pair.plus)) ∧
      FiniteOn f u := by
  classical
  let T' := T.image φ.toRingHom
  let s' := φ.toRingHom s
  have ht' : IsOpen (Ideal.span (T' : Set b.Ring) : Set b.Ring) := by
    unfold T'
    rw [Finset.coe_image,←Ideal.map_span]
    exact hf.isTopologicallyFiniteType.isTopologicallyFiniteType_toRingHom.isAdicHom.isOpen_map ht
  have hp : IsOpen (Ideal.span (insert s' (T' : Set b.Ring)) : Set b.Ring) :=
    AddSubgroup.isOpen_mono (H₁ := (Ideal.span (T' : Set b.Ring)).toAddSubgroup)
      (H₂ := (Ideal.span (insert s' (T' : Set b.Ring))).toAddSubgroup)
      (Ideal.span_mono (Set.subset_insert _ _)) ht'
  let a' := a.rationalLocalization T s ht
  let b' := b.rationalLocalization T' s' ht'
  let P := a.pairOfDefinition
  let Q := b.pairOfDefinition
  let L := Localization.Away s
  let M := Localization.Away s'
  let d := P.hasDenominatorPower_of_isOpen_span T s L ht
  let e := Q.hasDenominatorPower_of_isOpen_span T' s' M ht'
  let _ := P.locUniformSpace T s L d
  have _ := P.isUniformAddGroup_locUniformSpace T s L d
  have _ := P.isTopologicalRing_locUniformSpace T s L d
  have _ := P.isHuberRing_completion_locTopology T s L d
  let _ := Q.locUniformSpace T' s' M e
  have _ := Q.isUniformAddGroup_locUniformSpace T' s' M e
  have _ := Q.isTopologicalRing_locUniformSpace T' s' M e
  have _ := Q.isHuberRing_completion_locTopology T' s' M e
  have hT : ∀ t ∈ T, φ.toRingHom t ∈ T' := fun t h ↦ Finset.mem_image_of_mem _ h
  have ha : IsTateRing a'.Ring := by
    rcases hs with hs | ⟨ha,_⟩
    · exact P.isTateRing_completion_locTopology_of_isTopologicallyNilpotent T s L d hs
    · exact P.isTateRing_completion_locTopology_of_isTateRing T s L d
  have hb : IsTateRing b'.Ring := by
    rcases hs with hs | ⟨_,hb⟩
    · exact Q.isTateRing_completion_locTopology_of_isTopologicallyNilpotent T' s' M e
        (hs.map φ.continuous_toRingHom)
    · exact Q.isTateRing_completion_locTopology_of_isTateRing T' s' M e
  let ψ : a'.pair.Hom b'.pair :=
    P.completionLocPairMap a.pair a.le_plus T s L d Q b.pair b.le_plus φ T' s' M e rfl hT
  have hψ : ψ.IsFinite :=
    localized_finite P a.pair a.le_plus T s L d Q b.pair b.le_plus φ T' M e hT hf
      (fun _ h ↦ Finset.mem_image.mp h) hp ha
  have hcomp : ψ.comp (a.rationalLocalizationHom T s ht) =
      (b.rationalLocalizationHom T' s' ht').comp φ :=
    P.completionLocPairMap_comp_toCompletionLocHom a.pair a.le_plus T s L d Q b.pair b.le_plus
      φ T' s' M e rfl hT
  have hra : Set.range a'.hom.base = _ :=
    range_ofRationalLocalization_hom_base P a.le_plus a.isSheaf a.hom T s ht
  have hrb : Set.range b'.hom.base = _ :=
    range_ofRationalLocalization_hom_base Q b.le_plus b.isSheaf b.hom T' s' ht'
  refine ⟨tate_chart a' ha,hra,finite_of_square f a' b' ψ hψ ?_ ?_ ha hb⟩
  · change (a.rationalLocalization T s ht).pairComap b' ψ ≫
      (a.rationalLocalization T s ht).hom = _
    rw [←pairComap_comp_rationalLocalizationHom_comp_hom,hcomp,pairComap_comp a b,
      Category.assoc,hc]
    exact (Category.assoc _ _ _).symm
  · rw [hra,hrb]
    exact finite_preimage f a b φ hc hr T s

end ScottishTwentyFive.Eventual.Rigid
end
