module
public import LocalPerfectoid.Questions.Q27.Approximation
public import TauCeti.RingTheory.Huber.Normed
public import Mathlib.Analysis.Normed.Algebra.Basic

/-! # From arbitrarily fine congruence obstructions to unbounded cohomology -/

@[expose] public section
noncomputable section
namespace ScottishTwentySeven
open TauCeti TauCeti.Huber Topology Filter
open scoped ScottishThirtyNine.Charts.Integral
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 500000

variable (K A : Type) [NontriviallyNormedField K] [NormedCommRing A]
  [IsUltrametricDist A] [CompleteSpace A] [NormedAlgebra K A] [IsTateRing A]
  [IsStablyUniform A]

local notation "O" => powerBoundedSubring A

omit [CompleteSpace A] [IsStablyUniform A] in
/-- A nonzero scalar in the ideal of any integral unit of the analytic ring. -/
theorem small_unit (u : O) (hu : IsUnit (u:A)) :
    ∃ c : K, c ≠ 0 ∧ ∃ v : O, (v:A) * u = algebraMap K A c := by
  obtain ⟨π,hπ,hπ'⟩ := NormedField.exists_norm_lt_one K
  have h : Tendsto (fun n : ℕ ↦ algebraMap K A (π^n) * (↑hu.unit⁻¹:A)) atTop (𝓝 0) := by
    simpa using ((continuous_algebraMap K A).continuousAt.tendsto.comp
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hπ')).mul_const (↑hu.unit⁻¹:A)
  obtain ⟨n,hn⟩ := (h.eventually ((isOpen_powerBoundedSubring A).mem_nhds (zero_mem _))).exists
  exact ⟨π^n,pow_ne_zero _ (norm_pos_iff.mp hπ),⟨_,hn⟩,by
    change algebraMap K A _ * (↑hu.unit⁻¹:A) * _ = _
    rw [mul_assoc,IsUnit.val_inv_mul,mul_one]⟩

/-- Every unit of the analytic ring lying in the plus ring acts
nontrivially on some integral cohomology class. -/
theorem unbounded (hp : IsPowMul (‖·‖ : A → ℝ))
    (h : ∀ c : K, c ≠ 0 → ∃ (d : Aˣ) (y z : A), ‖(d:A)‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧
        z^2 = y*(y-d)*z ∧ ∀ w : A, ¬ ‖(↑d⁻¹:A)*(y*w-algebraMap K A c*z)‖ ≤ 1)
    (P : PairOfDefinition A) (u : O) (hu : IsUnit (u:A)) :
    ∃ z : H1 P, u • z ≠ 0 := by
  by_contra! hk
  obtain ⟨c,hc,v,hv⟩ := small_unit K A u hu
  obtain ⟨d,y,z,hd,hy,he,ho⟩ := h c hc
  obtain ⟨π,hπ⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  have bound (a : A) : a ∈ O ↔ ‖a‖ ≤ 1 :=
    mem_powerBoundedSubring.trans (hπ.isPowerBounded_iff_norm_le_one hp)
  have hkill : ∀ b : H1 P, (v*u) • b = 0 := by
    intro b
    rw [mul_smul,hk,smul_zero]
  obtain ⟨w,hw⟩ := Geometry.approximation P y z d ((bound y).mpr hy) ((bound d).mpr hd) he
    (v*u) hkill
  rw [Subring.coe_mul,hv] at hw
  exact ho w ((bound _).mp hw)

end ScottishTwentySeven
end
