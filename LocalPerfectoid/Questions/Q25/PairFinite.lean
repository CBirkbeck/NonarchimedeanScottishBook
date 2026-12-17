module
public import LocalPerfectoid.Questions.Q25.RationalTower
public import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.Finite.Basic
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.LocallyTate

/-! # Complete analytic charts for a finite morphism -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace

theorem AffineOpen.of_tate {X : AdicSpace.{0}} {V : Opens X.obj}
    (h : V ∈ X.obj.tateAffinoidOpens) :
    ∃ a : AffineOpen X.obj, Set.range a.j.base = (V : Set X.obj) := by
  obtain ⟨A, _, _, _, _, _, _, _, S, P, hP, ⟨e⟩⟩ := (isTateAffinoid_iff _).mp
    ((mem_propOpens_iff _).mp h)
  let a : AffineOpen X.obj := {
    B := A
    S := S
    hS := (isSheafyForEveryPresentation_iff_isRingOfIntegralElements_and_isSheaf P).mpr
      ⟨S.isRingOfIntegralElements, AdicSpace.isSheaf_of_restrict_iso P hP e⟩
    Q := P
    hQ := hP
    j := e.inv ≫ X.obj.ofRestrict V.isOpenEmbedding
    hj := inferInstance }
  refine ⟨a, ?_⟩
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact (e.inv.base y).property
  · intro hx
    let y : X.obj.restrict V.isOpenEmbedding := ⟨x, hx⟩
    refine ⟨e.hom.base y, ?_⟩
    exact congrArg (fun g ↦ (X.obj.ofRestrict V.isOpenEmbedding).base (g.base y)) e.hom_inv_id

theorem AffineOpen.of_tate_chart {X : AdicSpace.{0}} {V : Opens X.obj}
    {Y : PreAdicSpace.{0}} (e : X.obj.restrict V.isOpenEmbedding ≅ Y)
    {W : Opens Y} (h : W ∈ Y.tateAffinoidOpens) :
    ∃ a : AffineOpen X.obj, ∀ x : X.obj,
      x ∈ Set.range a.j.base ↔ ∃ hx : x ∈ V, e.hom.base ⟨x, hx⟩ ∈ W := by
  obtain ⟨a, ha⟩ := AffineOpen.of_tate (X := X)
    ((mem_propOpens_restrict_iff X.obj V.isOpenEmbedding isTateAffinoid _).mp
      ((map_hom_base_mem_propOpens_iff isTateAffinoid e).mpr h))
  refine ⟨a, fun x ↦ ?_⟩
  rw [ha]
  constructor
  · rintro ⟨⟨x, hx⟩, hx', rfl⟩
    exact ⟨hx, hx'⟩
  · rintro ⟨hx, hx'⟩
    exact ⟨⟨x, hx⟩, hx', rfl⟩

/-- The target-local condition in Tau Ceti allows non-Tate affinoids.
At an analytic target point it supplies an actual Tate affinoid chart
whose entire preimage is also an actual Tate affinoid chart. -/
theorem finite_pair {X Y : AdicSpace.{0}} (f : X ⟶ Y) (hf : AdicSpace.IsFinite f)
    (y : Y.obj) (hy : y ∈ Y.obj.analyticPoints) :
    ∃ b : AffineOpen Y.obj, y ∈ b.U ∧
      ∃ a : AffineOpen X.obj, Set.range a.j.base = f.hom.base ⁻¹' Set.range b.j.base := by
  classical
  obtain ⟨V, hyV, A, _, _, _, _, _, _, _, S, P, hP, B, _, _, _, _, _, _, _, T, Q, hQ, φ, hφ,
    hs, eV, eU, hfac⟩ :=
    (AdicSpace.targetLocally_iff f).mp ((AdicSpace.isFinite_iff f).mp hf) y
  let y' : Y.obj.restrict V.isOpenEmbedding := ⟨y, hyV⟩
  have hy' : y' ∈ (Y.obj.restrict V.isOpenEmbedding).analyticPoints := by
    rw [analyticPoints_restrict]
    exact hy
  obtain ⟨G, hG⟩ := P.fg_idealOfDefinition
  have hz : (eV.hom.base y' : spa S.plus).val ∈ spaAnalytic S.plus := by
    have h := mapsTo_analyticPoints_of_isOpenImmersion eV.hom hy'
    rw [analyticPoints_presentationLimitPreAdicSpace] at h
    exact h
  rw [spaAnalytic_eq_biUnion_rationalSubset P S.plus G hG] at hz
  obtain ⟨g, hg, hyg⟩ := Set.mem_iUnion₂.mp hz
  let t : Finset A := G.image (↑)
  have ht : IsOpen (Ideal.span (t : Set A) : Set A) := by
    unfold t
    rw [P.span_image_eq_extendedIdealOfDefinition G hG]
    exact P.isOpen_extendedIdealOfDefinition
  have hs' : IsTopologicallyNilpotent (g : A) :=
    P.isTopologicallyNilpotent_of_mem_idealOfDefinition
      (hG ▸ Ideal.subset_span (Finset.mem_coe.mpr hg))
  have ht' : IsOpen (Ideal.span (t.image φ.toRingHom : Set B) : Set B) := by
    rw [Finset.coe_image, ← Ideal.map_span]
    exact hφ.isTopologicallyFiniteType.isTopologicallyFiniteType_toRingHom.isAdicHom.isOpen_map ht
  obtain ⟨b, hb⟩ := AffineOpen.of_tate_chart (X := Y) eV
    (spaBasicOpen_mem_tateAffinoidOpens_of_isTopologicallyNilpotent P S.plus _ hP ht hs')
  obtain ⟨a, ha⟩ := AffineOpen.of_tate_chart (X := X) eU
    (spaBasicOpen_mem_tateAffinoidOpens_of_isTopologicallyNilpotent Q T.plus _ hQ ht'
      (hs'.map φ.continuous_toRingHom))
  refine ⟨b, (hb y).mpr ⟨hyV, mem_spaBasicOpen.mpr hyg⟩, a, ?_⟩
  ext x
  rw [Set.mem_preimage, ha, hb]
  apply exists_congr
  intro hx
  let x' : X.obj.restrict ((Opens.map f.hom.base).obj V).isOpenEmbedding := ⟨x, hx⟩
  let r := spaComapTopHom φ.toRingHom φ.continuous_toRingHom φ.map_mem_plus
  let m := presentationLimitPreAdicSpaceComap φ.toRingHom φ.continuous_toRingHom φ.map_mem_plus
    S.isRingOfIntegralElements.isPowerBounded_of_mem
    T.isRingOfIntegralElements.isPowerBounded_of_mem hP hQ hs
  have hm : m.base (eU.hom.base x') = r (eU.hom.base x') := by
    apply Subtype.ext
    exact (presentationLimitPreAdicSpaceComap_base_val _ _ _ _ _ _ _ _ _).trans
      (spaComap_val _ _ _ _ _ _).symm
  have hx' : (⟨f.hom.base x, hx⟩ : Y.obj.restrict V.isOpenEmbedding) =
      eV.inv.base (r (eU.hom.base x')) := by
    rw [← hm]
    exact Subtype.ext (congrArg (fun k ↦ k.base x') hfac)
  rw [← map_spaComapTopHom_obj_spaBasicOpen _ φ.continuous_toRingHom φ.map_mem_plus, hx']
  have he := congrArg (fun k ↦ k.base (r (eU.hom.base x'))) eV.inv_hom_id
  change eV.hom.base (eV.inv.base _) = r (eU.hom.base x') at he
  rw [he]
  rfl

/-- The charts with full affinoid inverse image form a basis on
the analytic locus of the target. -/
theorem finite_basis {X Y : AdicSpace.{0}} (f : X ⟶ Y) (hf : AdicSpace.IsFinite f)
    (y : Y.obj) (hy : y ∈ Y.obj.analyticPoints) (W : Opens Y.obj) (hw : y ∈ W) :
    ∃ b : AffineOpen Y.obj, y ∈ b.U ∧ b.U ≤ W ∧
      ∃ a : AffineOpen X.obj, Set.range a.j.base = f.hom.base ⁻¹' Set.range b.j.base := by
  obtain ⟨b, ⟨z, rfl⟩, a, ha⟩ := finite_pair f hf y hy
  obtain ⟨p, hp, hz, hle⟩ := exists_presentation_mem_spaBasicOpen_le b.Q
    (show z ∈ (Opens.map b.j.base).obj W from hw)
  have hu : spaBasicOpen b.S.plus p.num p.den ∈ spaRationalOpens b.S.plus :=
    spaBasicOpen_mem_spaRationalOpens hp
  obtain ⟨d, hd⟩ := b.restrict_rational _ hu
  obtain ⟨c, hc⟩ := AffineOpen.rational_inverse f.hom a b ha _ hu
  have e : (d.U : Set Y.obj) = _ := hd
  refine ⟨d, ?_, ?_, c, by rw [hd, hc]⟩
  · change b.j.base z ∈ (d.U : Set Y.obj)
    rw [e]
    exact Set.mem_image_of_mem b.j.base hz
  · intro x hx
    obtain ⟨u, hu, rfl⟩ := e ▸ show x ∈ (d.U : Set Y.obj) from hx
    exact hle hu

end ScottishTwentyFive.Eventual.Rigid
end
