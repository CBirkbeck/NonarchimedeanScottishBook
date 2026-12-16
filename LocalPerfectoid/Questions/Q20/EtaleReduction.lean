module
public import LocalPerfectoid.Questions.Q20.CanonicalTarget

/-! # The general Swan question is equivalent to the finite étale perfectoid theorem -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell
open TensorProduct Solvable SwanObject Function TauCeti TauCeti.Huber TauCeti.Perfectoid Topology UniformSpace Polynomial

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 260000


variable (p : ℕ) [hp : Fact p.Prime]

theorem lift_of_etale (ap : EtaleAscent p) : LiftTarget p := by
  intro A B G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hi d hd he hC
  obtain ⟨w,hw,hdiv⟩ := small_parameter (A := A) (p := p)
  have : IsUniform A := IsPerfectoidTateRing.isUniform p
  have h₀ := hw.isTopologicallyNilpotent.mul_const d
  rw [zero_mul] at h₀
  obtain ⟨n,hn⟩ := (h₀.eventually_mem ((isOpen_powerBoundedSubring _).mem_nhds (zero_mem _))).exists
  let d' : powerBoundedSubring A := ⟨(w:A)^n * d,hn⟩
  have hu := hw.isUnit.pow n
  obtain ⟨P⟩ := IsHuberRing.nonempty_pairOfDefinition (A := A)
  refine Regions.canonical_target p G hi P w hw hdiv d' (dvd_mul_of_dvd_right hd _) ?_ (hC.mul hu) ap
  intro S _ _ hd'
  apply he
  change IsUnit (algebraMap A S ((w:A)^n*d)) at hd'
  rw [map_mul] at hd'
  exact isUnit_of_mul_isUnit_right hd'

/-- Finite étale ascent with p invertible suffices even for bases with p-torsion. -/
theorem finite_iff_etale :
  (∀ (R : Type) [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
    [IsTopologicalRing R] [IsTateRing R] [CompleteSpace R] [T2Space R]
    [IsPerfectoidTateRing p R] (w : powerBoundedSubring R)
    (hw : IsPseudoUniformizer (w:R)), FiniteCase p w hw) ↔ EtaleAscent p :=
  ⟨etale_of_finite p, fun h ↦ (finite_iff_lift p).mpr (lift_of_etale p h)⟩

/-- The same input proves perfectoidness of the uniform completion of every
integral Swan-seminormal extension, with no finiteness hypothesis. -/
theorem perfectoid_of_etale_ascent (ap : EtaleAscent p) {A B : Type}
    [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [IsTateRing A] [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A]
    [CommRing B] [Algebra A B] [Algebra.IsIntegral A B] (w : powerBoundedSubring A)
    (hw : IsPseudoUniformizer (w:A)) (hs : SwanSeminormal B) :
    PerfectoidCompletion B w p hw :=
  sufficient (finite_iff_monic.mp ((finite_iff_etale p).mpr ap A w hw)) hs

end ScottishTwenty.Shell
end
