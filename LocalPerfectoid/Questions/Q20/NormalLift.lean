module
public import LocalPerfectoid.Questions.Q20.ShellScale

/-! # Reduction to one prescribed normalization and power-bounded cuts -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell
open TensorProduct Solvable SwanObject Function TauCeti TauCeti.Huber TauCeti.Perfectoid Topology UniformSpace Polynomial

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 260000


/-- It suffices to work with one scale, including on the zero ring. -/
def NormalLift (p : ℕ) [Fact p.Prime] (c : ℝ) : Prop :=
  ∀ (A B G : Type) [NormedCommRing A] [CompleteSpace A] [IsUltrametricDist A]
    [IsTateRing A] [IsPerfectoidTateRing p A]
    [CommRing B] [Algebra A B] [Module.Finite A B] [IsReduced B] [Group G] [Fintype G]
    [MulSemiringAction G B] [SMulCommClass G A B] [Algebra.IsInvariant A B G],
    Injective (algebraMap A B) → ∀ _w : Scale A c, IsPowMul (‖·‖ : A → ℝ) →
    (∀ x : powerBoundedSubring A, ‖(x:A)‖ ≤ 1) → ‖(p:A)‖ ≤ c^(8*p) →
    ∀ d : powerBoundedSubring A, (p:A) ∣ (d:A) →
    (∀ (S : Type) [CommRing S] [Algebra A S], IsUnit (algebraMap A S d) →
      Algebra.Etale S (S ⊗[A] B)) →
    ClosedTarget (d:A) p G B → HasTarget p G A B

variable (p : ℕ) [hp : Fact p.Prime] {c : ℝ} (hc : 0 < c) (hc' : c < 1)

include hc hc' in
theorem lift_of_normal (h : NormalLift p c) : LiftTarget p := by
  intro A B G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hi d hd he hC
  obtain ⟨w,hw,hdiv⟩ := small_parameter (A := A) (p := p)
  have : IsUniform A := IsPerfectoidTateRing.isUniform p
  have h₀ := hw.isTopologicallyNilpotent.mul_const d
  rw [zero_mul] at h₀
  obtain ⟨n,hn⟩ := (h₀.eventually_mem ((isOpen_powerBoundedSubring _).mem_nhds (zero_mem _))).exists
  let d' : powerBoundedSubring A := ⟨(w:A)^n * d,hn⟩
  have hu := hw.isUnit.pow n
  let := normalized hw hc hc'
  let := normalized_ultra hw hc hc'
  let v := normalized_scale hw hc hc'
  have hpow := normalized_pow hw hc hc'
  have h₁ (x : powerBoundedSubring A) : ‖(x:A)‖ ≤ 1 :=
    (hw.isPowerBounded_iff_norm_le_one hpow).mp (mem_powerBoundedSubring.mp x.property)
  have h₂ : ‖(p:A)‖ ≤ c^(8*p) := by
    obtain ⟨z,hz⟩ := hdiv
    have heq : (p:A) = (w:A)^(8*p)*z := by
      simpa only [map_natCast,map_mul,map_pow,Subring.coe_subtype] using
        congrArg (powerBoundedSubring A).subtype hz
    rw [heq]
    apply (norm_mul_le _ _).trans
    have hw' : ‖(w:A)^(8*p)‖ = ‖(w:A)‖^(8*p) := hpow _ (by have := hp.out.pos; omega)
    rw [hw']
    exact (mul_le_of_le_one_right (by positivity) (h₁ z)).trans
      (pow_le_pow_left₀ (norm_nonneg _) v.small _)
  refine h A B G hi v hpow h₁ h₂ d' (dvd_mul_of_dvd_right hd _) ?_ (hC.mul hu)
  intro S _ _ hd'
  apply he
  change IsUnit (algebraMap A S ((w:A)^n*d)) at hd'
  rw [map_mul] at hd'
  exact isUnit_of_mul_isUnit_right hd'

include hc hc' in
theorem finite_iff_normal :
  (∀ (R : Type) [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
    [IsTopologicalRing R] [IsTateRing R] [CompleteSpace R] [T2Space R]
    [IsPerfectoidTateRing p R] (w : powerBoundedSubring R)
    (hw : IsPseudoUniformizer (w:R)), FiniteCase p w hw) ↔ NormalLift p c := by
  rw [finite_iff_lift]
  constructor
  · intro h A B G _ _ _ _ _ _ _ _ _ _ _ _ _ _ hi _ _ _ _ d hd he hC
    exact h A B G hi d hd he hC
  · exact lift_of_normal p hc hc'

end ScottishTwenty.Shell
end
