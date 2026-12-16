module
public import LocalPerfectoid.Questions.Q20.RationalPoints
public import TauCeti.RingTheory.Huber.Uniform

/-! # Joint detection by rational shells and the closed boundary -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell.Regions

open TauCeti TauCeti.Huber TauCeti.Huber.PairOfDefinition TauCeti.ValuationSpectrum
open Filter Topology ScottishNine.LaurentTree

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 260000

variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [CompleteSpace A] [T0Space A] [IsTateRing A] [IsUniform A] (P : PairOfDefinition A)

/-- A family of rational presentations covering the complement of V(d)
detects power-boundedness together with the quotient by the closure of the radical.
There is no requirement on the plus rings or uniformity of the localizations. -/
theorem detect_of_cover (π : Aˣ) (d : A)
    (hπ : IsTopologicallyNilpotent (π:A)) {ι : Type} (U : ι → P.Presentation)
    (hU : ∀ v : spa (powerBoundedSubring A), v.val.valuation d ≠ 0 →
      ∃ i, v ∈ domain (powerBoundedSubring A) (U i))
    (x : A) (hz : IsPowerBounded (Ideal.Quotient.mk (Ideal.span {d}).radical.closure x))
    (ha : ∀ i, IsPowerBounded (sectionMap (U i) x)) : IsPowerBounded x := by
  rw [isPowerBounded_iff]
  refine ((isBounded_singleton (↑π⁻¹ : A)).mul
    IsUniform.isBounded_powerBoundedSubring).subset ?_
  rintro _ ⟨m,rfl⟩
  have hm : (π:A) * x^m ∈ powerBoundedSubring A := by
    apply mem_of_forall_vle_one (isOpen_powerBoundedSubring _)
    intro v hv
    by_cases h : v.valuation d = 0
    · obtain ⟨w,hc,hw⟩ := closed_lift v ((mem_spa_iff _ _).mp hv).1 h
      rw [←hw]
      exact vle_scaled _ continuous_quotient_mk' w hc hπ hz m
    · obtain ⟨i,hi⟩ := hU ⟨v,hv⟩ h
      obtain ⟨w,hc,hw⟩ := lift (U i) ⟨v,hv⟩ hi
      change comap (sectionMap (U i)) w = v at hw
      rw [←hw]
      exact vle_scaled _ (sectionMap_continuous _) w hc hπ (ha i) m
  exact ⟨_,Set.mem_singleton _,_,hm,Units.inv_mul_cancel_left π _⟩

theorem detect (π : Aˣ) (d : A) (hπ : IsTopologicallyNilpotent (π:A))
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) (x : A)
    (hz : IsPowerBounded (Ideal.Quotient.mk (Ideal.span {d}).radical.closure x))
    (ha : ∀ i, IsPowerBounded (sectionMap (annulus P π d n i) x)) : IsPowerBounded x :=
  detect_of_cover P π d hπ _ (fun v ↦ cover P π d v hπ hn) x hz ha

theorem detect_pow (π : Aˣ) (d : A) (hπ : IsTopologicallyNilpotent (π:A))
    {p : ℕ} (hp : p.Prime) {e : ℕ → ℕ} (he : Tendsto e atTop atTop) (x : A)
    (hz : IsPowerBounded (Ideal.Quotient.mk (Ideal.span {d}).radical.closure x))
    (ha : ∀ i, IsPowerBounded (sectionMap (annulus P π d (fun i ↦ p^(e i)) i) x)) :
    IsPowerBounded x :=
  detect_of_cover P π d hπ _ (fun v ↦ cover_pow P π d v hπ hp he) x hz ha

end ScottishTwenty.Shell.Regions
end
