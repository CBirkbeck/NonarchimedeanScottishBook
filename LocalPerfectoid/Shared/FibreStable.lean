module

public import LocalPerfectoid.Shared.FibreStableTransfer
public import TauCeti.RingTheory.Huber.LocalizationTopology.Restriction

/-!
# Stable uniformity of the Gauss example

A chart missing the conductor is perfectoid. On the remaining charts we
apply the algebraic conductor estimate before completing. No exactness of
completion is assumed.
-/

@[expose] public section
namespace LocalPerfectoid.Fibres
open LocalPerfectoid.Sparse TauCeti.Huber TauCeti.Perfectoid TauCeti.Localization UniformSpace

variable {K F : Type} [NontriviallyNormedField K] [NontriviallyNormedField F]
  (g : GaussMap K ℚ F) (p : ℕ)

set_option maxHeartbeats 1200000 in
theorem stable [Fact p.Prime] [CharP K p] [PerfectRing K p] [CharP F p]
    [CompleteSpace F] [IsUltrametricDist F] :
    letI := tate g (Allowed p)
    IsStablyUniform (B g p) := by
  let _ := tate g (Allowed p)
  let _ := tate g (Full p)
  let _ := (poly g (Full p)).isClosed_topologicalClosure.completeSpace_coe
  let _ := (poly g (Allowed p)).isClosed_topologicalClosure.completeSpace_coe
  have : CharP (D g p) p :=
    ((D g p).subtype.charP_iff (D g p).subtype_injective p).mpr inferInstance
  have := full_perfect g p
  have : IsStablyUniform (D g p) := isStablyUniform_of_perfectRing (CharP.cast_eq_zero _ p)
  let e := Subring.inclusion (le_BD g p)
  have he : Function.Injective e := Subring.inclusion_injective _
  have hi : Isometry e := Isometry.of_dist_eq fun _ _ => rfl
  obtain ⟨P,hP⟩ := isUniform_iff_exists_pairOfDefinition_ringOfDefinition_eq.mp (uniform g (Allowed p))
  obtain ⟨Q,hQ⟩ := isUniform_iff_exists_pairOfDefinition_ringOfDefinition_eq.mp (uniform g (Full p))
  have hr (a : B g p) : e a ∈ Q.ringOfDefinition ↔ a ∈ P.ringOfDefinition := by
    rw [hP,hQ,mem_powerBoundedSubring,mem_powerBoundedSubring]
    refine ⟨fun h => ?_, fun h => h.map_of_isTateRing hi.continuous.continuousAt⟩
    have h' : IsPowerBounded ((D g p).subtype (e a)) :=
      h.map_of_isTateRing continuous_subtypeVal.continuousAt
    exact IsPowerBounded.of_norm_le_one (isPowerBounded_iff_norm_le_one.mp h')
  have hc : ∀ b : D g p, e (T g p) * b ∈ e.range := fun b => ⟨timesT g p b,rfl⟩
  have ht : T g p ∈ P.ringOfDefinition := by
    rw [hP,mem_powerBoundedSubring]
    exact IsPowerBounded.of_norm_le_one (g.norm_X 2).le
  apply (isStablyUniform_iff_forall_isUniform_completionLocObj P).mpr
  intro L s hL
  have hspan := IsTateRing.eq_top_of_isOpen hL
  let c : RationalChart (B g p) := ⟨s,L,hspan⟩
  let S := Localization.Away s
  let hden := P.hasDenominatorPower_of_isOpen_span L s S hL
  let _ := P.locUniformSpace L s S hden
  have _ := P.isUniformAddGroup_locUniformSpace L s S hden
  have _ := P.isTopologicalRing_locUniformSpace L s S hden
  have _ := P.isTateRing_completion_locTopology_of_isTateRing L s S hden
  let φ := P.toCompletionLoc L s S hden
  have hφ : Continuous φ := P.continuous_toCompletionLoc L s S hden
  have hs : IsUnit (φ s) := P.isUnit_toCompletionLoc_of_dvd L s S hden dvd_rfl
  rw [P.completionLocObj_obj]
  change IsUniform (Completion S)
  by_cases h : IsUnit (φ (T g p))
  · have : IsPerfectoidTateRing p (Completion S) := perfectoid_away g c P h
    exact IsPerfectoidTateRing.isUniform p
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact h (IsUnit.mul_iff.mp (show IsUnit (φ (T g p) * φ 0) by
      rw [← map_mul,mul_zero]; exact hs)).1
  obtain ⟨u,hu⟩ := approximate_unit g p φ hφ h s hs
  refine Control.uniform_conductor P hP Q e he hi.continuous hr s hs0 L hspan
    (T g p) u ht hu hc ?_ hden
  intro f hf
  have hx : IsPowerBounded ((divBy f s : S) : Completion S) :=
    isPowerBounded_completion_coe_of_isPowerBounded
      (P.isPowerBounded_divBy_locUniformSpace L s S hden hf)
  obtain ⟨a,ha,ha'⟩ := approximate_fraction g p φ hφ h s f u hu hs _ hx
    (P.map_divBy_mul_toCompletionLoc L s S hden f (RingHom.id (Completion S))).symm
  exact ⟨a, by rw [hP,mem_powerBoundedSubring]; exact ha,ha'⟩

end LocalPerfectoid.Fibres
