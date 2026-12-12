module

public import TauCeti.RingTheory.Huber.StableUniform
import TauCeti.RingTheory.Huber.LocalizationTopology.BaseChange
import TauCeti.RingTheory.Huber.OpenIdeal

public section
namespace ScottishFive
open TauCeti.Huber UniformSpace
variable {A B : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A]
  [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsTateRing B]

/-- Pull back stable uniformity by a topological ring isomorphism. The
induced maps of corresponding rational localizations are inverse by the
universal property of the completed localizations. -/
private theorem pull_stable (e : A ≃+* B) (he : Continuous e) (he' : Continuous e.symm)
    (hB : IsStablyUniform B) : IsStablyUniform A := by
  classical
  obtain ⟨Q⟩ := IsHuberRing.nonempty_pairOfDefinition (A := B)
  refine ⟨fun P T s hT => ?_⟩
  let U := T.image e
  have hU : IsOpen (Ideal.span (U : Set B) : Set B) := by
    have h := IsTateRing.isOpen_map_of_isOpen (e : A →+* B) hT
    rw [Ideal.map_span] at h
    simp only [U, Finset.coe_image]
    exact h
  let S := Localization.Away s
  let D := Localization.Away (e s)
  let d := P.hasDenominatorPower_of_isOpen_span T s S hT
  let d' := Q.hasDenominatorPower_of_isOpen_span U (e s) D hU
  let _ := P.locUniformSpace T s S d
  let _ := P.isUniformAddGroup_locUniformSpace T s S d
  let _ := P.isTopologicalRing_locUniformSpace T s S d
  let _ := Q.locUniformSpace U (e s) D d'
  let _ := Q.isUniformAddGroup_locUniformSpace U (e s) D d'
  let _ := Q.isTopologicalRing_locUniformSpace U (e s) D d'
  obtain ⟨f, ⟨hf, hff⟩, -⟩ := P.existsUnique_continuous_ringHom_comp_toCompletionLoc_eq
    T s S d Q (e : A →+* B) he.continuousAt U (e s) D d' rfl
    (fun _ ht => Finset.mem_image_of_mem e ht)
  have hinv : ∀ t ∈ U, e.symm t ∈ T := by
    intro t ht
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ht
    rwa [e.symm_apply_apply]
  obtain ⟨g, ⟨hg, hgg⟩, -⟩ := Q.existsUnique_continuous_ringHom_comp_toCompletionLoc_eq
    U (e s) D d' P (e.symm : B →+* A) he'.continuousAt T s S d (e.symm_apply_apply s) hinv
  have hfg : f.comp g = RingHom.id (Completion D) := by
    refine Q.eq_id_of_comp_toCompletionLoc_eq_self U (e s) D d' _ (hf.comp hg) ?_
    rw [RingHom.comp_assoc, hgg, ← RingHom.comp_assoc, hff, RingHom.comp_assoc,
      RingEquiv.comp_symm, RingHom.comp_id]
  have hgf : g.comp f = RingHom.id (Completion S) := by
    refine P.eq_id_of_comp_toCompletionLoc_eq_self T s S d _ (hg.comp hf) ?_
    rw [RingHom.comp_assoc, hff, ← RingHom.comp_assoc, hgg, RingHom.comp_assoc,
      RingEquiv.symm_comp, RingHom.comp_id]
  exact (isUniform_iff_of_ringEquiv (RingEquiv.ofRingHom f g hfg hgf) hf hg).mpr
    (hB.isUniform_rationalLocalization Q U (e s) hU)

/-- Stable uniformity is invariant under topological ring isomorphism.
The two Tate rings need not be complete or Hausdorff. -/
theorem isStablyUniform_iff_of_ringEquiv (e : A ≃+* B) (he : Continuous e)
    (he' : Continuous e.symm) : IsStablyUniform A ↔ IsStablyUniform B :=
  ⟨pull_stable e.symm he' he, pull_stable e he he'⟩

end ScottishFive
