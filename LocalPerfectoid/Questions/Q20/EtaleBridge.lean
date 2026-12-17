module
public import LocalPerfectoid.Questions.Q20.CompletionCriterion
public import LocalPerfectoid.Questions.Q20.EtaleLattice
public import TauCeti.RingTheory.Perfectoid.Pair

/-! # Comparison with the natural topology on a finite étale algebra -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Content
open TauCeti TauCeti.Huber TauCeti.Perfectoid

variable {A B : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    [CommRing B] [Algebra A B] [Module.Finite A B]
    [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B] [IsTateRing B]
    [CompleteSpace B] [T2Space B] [IsModuleTopology A B]
    {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidTateRing p A]

local notation "S" => powerBoundedSubring A
local notation "T" => plus A B

/-- Perfectoidness for the natural topology suffices for the algebraic uniform completion. -/
theorem perfectoid_of_moduleTopology [IsPerfectoidTateRing p B]
    (w : S) (hw : IsPseudoUniformizer (w : A)) : PerfectoidCompletion B w p hw := by
  have hl := plus_integral (A := A) (B := B)
  obtain ⟨v, hv, hd, _⟩ := IsPerfectoidTateRing.exists_pseudoUniformizer (R := A) (p := p)
  apply completion_of_surjective B w hw v hv hd
  intro x
  obtain ⟨y, hy⟩ := hl.exists_natCast_dvd_sub_pow (p := p) x
  refine ⟨y, dvd_trans ?_ hy⟩
  simpa only [parameter, map_pow, map_natCast] using map_dvd (algebraMap (S) (T)) hd

/-- The two tests agree for every finite algebra that is uniform for its natural topology. -/
theorem moduleTopology_iff [IsUniform B] (w : S) (hw : IsPseudoUniformizer (w : A)) :
    PerfectoidCompletion B w p hw ↔ IsPerfectoidTateRing p B := by
  refine ⟨fun h ↦ ?_, fun _ ↦ perfectoid_of_moduleTopology w hw⟩
  have hl := plus_integral (A := A) (B := B)
  obtain ⟨v, hv, hd, _⟩ := IsPerfectoidTateRing.exists_pseudoUniformizer (R := A) (p := p)
  have hu : IsPseudoUniformizer (parameter B v).val := hv.map (continuous_algebraMap A B)
  have hd' : parameter B v ^ p ∣ (p : T) := by
    simpa only [parameter, map_pow, map_natCast] using map_dvd (algebraMap (S) (T)) hd
  apply IsPerfectoidTateRing.of_bijective_frobeniusModPow hl.isOpen hl.isBounded
    (π := parameter B v) hu hd'
  constructor
  · rw [frobeniusModPow_injective_iff]
    intro x hx
    exact (IsIntegrallyClosedIn.pow_dvd_pow_iff hp.out.ne_zero
      (show IsUnit (algebraMap (T) B (parameter B v)) from hu.isUnit)).mp hx
  · rw [frobeniusModPow_surjective_iff]
    exact (completion_iff_roots w hw v hv hd).mp h

/-- For finite étale algebras, the only missing input to the uniform completion
assertion is finite étale ascent of perfectoidness in the natural topology. -/
theorem etale_iff [Algebra.Etale A B] (w : S) (hw : IsPseudoUniformizer (w : A)) :
    PerfectoidCompletion B w p hw ↔ IsPerfectoidTateRing p B := by
  have := IsPerfectoidTateRing.isUniform p (R := A)
  have : IsUniform B := IsUniform.of_isModuleTopology_of_etale (A := A)
  exact moduleTopology_iff w hw

end ScottishTwenty.Content
end
