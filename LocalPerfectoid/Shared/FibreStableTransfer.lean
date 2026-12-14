module

public import LocalPerfectoid.Shared.FibreStableLocal

/-!
# Uniformity on a chart meeting the conductor
-/

@[expose] public section
namespace LocalPerfectoid.Fibres.Control
open TauCeti.Huber TauCeti.Localization Topology UniformSpace Pointwise

private theorem clear {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    (W : Subring A) (ho : IsOpen (W : Set A)) {w : A} (hw : IsPseudoUniformizer w)
    (x : A) : ∃ n : ℕ, w^n*x ∈ W := by
  obtain ⟨n,hn⟩ := (isBounded_singleton x).exists_pow_mul_subset hw.isTopologicallyNilpotent
    (ho.mem_nhds W.zero_mem)
  exact ⟨n,hn (Set.mul_mem_mul (Set.mem_singleton _) (Set.mem_singleton _))⟩

theorem uniform_conductor {A D : Type*} [CommRing A] [CommRing D]
    [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A]
    [TopologicalSpace D] [IsTopologicalRing D] [IsTateRing D]
    [IsStablyUniform D] [IsDomain D]
    (P : PairOfDefinition A) (hP : P.ringOfDefinition = powerBoundedSubring A)
    (Q : PairOfDefinition D)
    (e : A →+* D) (he : Function.Injective e) (hc : Continuous e)
    (hr : ∀ a, e a ∈ Q.ringOfDefinition ↔ a ∈ P.ringOfDefinition)
    (s : A) (hs : s ≠ 0) (L : Finset A) (hL : Ideal.span (L : Set A) = ⊤)
    (t u : A) (ht : t ∈ P.ringOfDefinition) (hu : 1-s*u ∈ vanishes t)
    (hcond : ∀ b : D, e t * b ∈ e.range)
    (hh : ∀ f ∈ L, ∃ a ∈ P.ringOfDefinition, f-s*a ∈ vanishes t)
    (hden : P.HasDenominatorPower L s (Localization.Away s)) :
    letI := P.locUniformSpace L s (Localization.Away s) hden
    letI := P.isUniformAddGroup_locUniformSpace L s (Localization.Away s) hden
    letI := P.isTopologicalRing_locUniformSpace L s (Localization.Away s) hden
    IsUniform (Completion (Localization.Away s)) := by
  classical
  let M := L.image e
  have hM : (M : Set D) = e '' (L : Set A) := Finset.coe_image
  have hMo : IsOpen (Ideal.span (M : Set D) : Set D) := by
    rw [hM,← Ideal.map_span,hL,Ideal.map_top]
    exact isOpen_univ
  let S := Localization.Away s
  let R := Localization.Away (e s)
  let hD := Q.hasDenominatorPower_of_isOpen_span M (e s) R hMo
  let _ := P.locUniformSpace L s S hden
  have _ := P.isUniformAddGroup_locUniformSpace L s S hden
  have _ := P.isTopologicalRing_locUniformSpace L s S hden
  have _ := P.isHuberRing_locUniformSpace L s S hden
  let _ := Q.locUniformSpace M (e s) R hD
  have _ := Q.isUniformAddGroup_locUniformSpace M (e s) R hD
  have _ := Q.isTopologicalRing_locUniformSpace M (e s) R hD
  have _ := Q.isHuberRing_locUniformSpace M (e s) R hD
  have hRu : IsUniform (Completion R) := IsStablyUniform.isUniform_rationalLocalization Q M (e s) hMo
  have : IsUniform R := isUniform_completion_iff.mp hRu
  have hsc : Continuous (algebraMap A S) := by
    rw [P.locUniformSpace_toTopologicalSpace]
    exact P.continuous_algebraMap_locTopology L s S hden
  have : IsTateRing S := IsTateRing.of_continuous hsc
  have hs' : IsUnit (((algebraMap D R).comp e) s) :=
    IsLocalization.Away.algebraMap_isUnit (e s)
  let j : S →+* R := IsLocalization.Away.lift s hs'
  have hj : ∀ a : A, j (algebraMap A S a) = algebraMap D R (e a) :=
    IsLocalization.Away.lift_eq s hs'
  have hjc : Continuous j := by
    rw [P.locUniformSpace_toTopologicalSpace]
    refine P.continuous_of_continuous_algebraMap_of_isPowerBounded L s S hden j ?_ ?_
    · have hd : Continuous (algebraMap D R) := by
        rw [Q.locUniformSpace_toTopologicalSpace]
        exact Q.continuous_algebraMap_locTopology M (e s) R hD
      exact (hd.comp hc).congr (fun a => (hj a).symm)
    · intro f hf
      rw [map_fraction e s j hj]
      exact Q.isPowerBounded_divBy_locUniformSpace M _ R hD (by rw [hM]; exact ⟨f,hf,rfl⟩)
  obtain ⟨w,hw⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  have hw' : w ∈ P.ringOfDefinition := by
    rw [hP,mem_powerBoundedSubring]
    exact IsPowerBounded.of_isTopologicallyNilpotent hw.isTopologicallyNilpotent
  have hVo : IsOpen (Q.locSubring M (e s) R : Set R) := by
    rw [Q.locUniformSpace_toTopologicalSpace]
    exact Q.isOpen_locSubring M _ R hD
  have hcond' : ∀ b ∈ Q.ringOfDefinition, e t * b ∈ Q.ringOfDefinition :=
    fun _ hb => Q.ringOfDefinition.mul_mem ((hr _).mpr ht) hb
  apply isUniform_completion_iff.mpr
  refine uniform_transfer j hjc (P.locSubring L s S) (Q.locSubring M (e s) R)
    (by rw [P.locUniformSpace_toTopologicalSpace]; exact P.isBounded_locSubring L s S hden) hVo _ (hw.map hsc) ?_
  exact local_bound e s j hj he hs P Q L M hM hr t u ht hu hcond hcond' hh w hw'
    (clear _ P.isOpen_ringOfDefinition hw) (clear _ hVo ((hw.map hsc).map hjc))

end LocalPerfectoid.Fibres.Control
