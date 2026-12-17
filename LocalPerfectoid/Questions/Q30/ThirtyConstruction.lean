module

public import LocalPerfectoid.Questions.Q30.ThirtyDual
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Normed.Group.Continuity
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Geometric witnesses for the stalk in Problem 30

In the ordinary annulus construction `e` is the forgetful map to the
ordinary annulus and `ρ` evaluates the scalar component at the outer
radius. The maps `d j` evaluate the singleton components there. The
scalar norm controls elements on which all these derivations vanish.

We use separate coefficient variables with derivatives of the form
`(π^h T^L)^n`. The floor and ceiling estimates for the proposed stalk
witnesses can then be replaced by a geometric bound independent of n.
This file does not assume the existence of any germs or convergent
sequences in a localization.
-/

@[expose] public section

namespace ScottishThirty
open Filter Topology

/-- Data on the base ring only. The unweighted coefficients `v i n`
are bounded for the ordinary norm, but their derivatives can be large. -/
structure Coordinates (A R K : Type) [NormedCommRing A] [NormedCommRing R]
    [NontriviallyNormedField K] where
  e : A →+* R
  ρ : A →+* K
  d : ℕ → A →+ K
  leibniz : ∀ j x y, d j (x * y) = ρ x * d j y + ρ y * d j x
  scalar_le : ∀ x, ‖ρ x‖ ≤ ‖e x‖
  ordinary_le : ∀ x, ‖e x‖ ≤ ‖x‖
  deriv_le : ∀ j x, ‖d j x‖ ≤ ‖x‖
  horizontal : ∀ x, (∀ j, d j x = 0) → ‖x‖ ≤ ‖e x‖
  π : A
  small : ‖π‖ < 1
  u : ℕ → A
  unitDisc : ∀ i, ‖ρ (u i)‖ ≤ 1
  constant : ∀ i j, d j (π * u i) = 0
  v : ℕ → ℕ → A
  bounded : ∀ i n, ‖e (v i n)‖ ≤ 1
  diagonal : ∀ i n, d i (v i n) * ρ (π * u i) ^ n = 1
  offDiag : ∀ i j n, i ≠ j → d j (v i n) = 0

namespace Coordinates
variable {A R K : Type} [NormedCommRing A] [NormedCommRing R]
    [NontriviallyNormedField K] (G : Coordinates A R K)

theorem continuous_scalar : Continuous G.ρ := by
  suffices LipschitzWith 1 G.ρ from this.continuous
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, NNReal.coe_one, one_mul]
  exact (G.scalar_le _).trans (G.ordinary_le _)

theorem continuous_deriv (j : ℕ) : Continuous (G.d j) := by
  suffices LipschitzWith 1 (G.d j) from this.continuous
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, NNReal.coe_one, one_mul]
  exact G.deriv_le _ _

/-- The monomial used to normalise a coefficient. -/
def W (i : ℕ) : A := G.π * G.u i

theorem W_small (i : ℕ) : ‖G.ρ (G.W i)‖ < 1 := by
  rw [W, map_mul]
  have h := norm_mul_le_of_le ((G.scalar_le G.π).trans (G.ordinary_le _)) (G.unitDisc i)
  rw [mul_one] at h
  exact h.trans_lt G.small

theorem W_nonzero (i : ℕ) : G.ρ (G.W i) ≠ 0 := by
  have h : G.d i (G.v i 1) * G.ρ (G.W i) ^ 1 = 1 := G.diagonal i 1
  intro he
  rw [he, pow_one, mul_zero] at h
  exact zero_ne_one h

theorem d_W_pow (i j n : ℕ) : G.d j (G.W i ^ n) = 0 := by
  induction n with
  | zero =>
    have h := G.leibniz j 1 1
    simp only [map_one, one_mul] at h
    rw [pow_zero]
    exact add_left_cancel (a := G.d j 1) (h.symm.trans (add_zero _).symm)
  | succ n ih =>
    rw [pow_succ, G.leibniz, ih, W, G.constant, mul_zero, mul_zero, add_zero]

/-- A sequence with fixed singleton component and small outer scalar component. -/
def z (i n : ℕ) : A := G.v i n * G.W i ^ n

theorem d_z (i j n : ℕ) : G.d j (G.z i n) = if i = j then 1 else 0 := by
  rw [z, G.leibniz, G.d_W_pow, mul_zero, zero_add, mul_comm, map_pow]
  split
  · subst j
    exact G.diagonal i n
  · rename_i h
    rw [G.offDiag i j n h, zero_mul]

theorem scalar_limit (i : ℕ) : Tendsto (fun n ↦ G.ρ (G.z i n)) atTop (𝓝 0) := by
  refine squeeze_zero_norm ?_ (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (G.W_small i))
  intro n
  rw [z, map_mul, map_pow]
  have h := norm_mul_le_of_le ((G.scalar_le _).trans (G.bounded i n))
    (norm_pow_le (G.ρ (G.W i)) n)
  rwa [one_mul] at h

/-- Consecutive coefficients after cancelling their derivative. -/
def step (i n : ℕ) : A := G.v i (n + 1) * G.W i - G.v i n

theorem difference (i n : ℕ) : G.z i (n + 1) - G.z i n = G.step i n * G.W i ^ n := by
  rw [z, z, step, pow_succ', sub_mul, mul_assoc]

theorem d_step (i j n : ℕ) : G.d j (G.step i n) = 0 := by
  have h := congrArg (G.d j) (G.difference i n)
  rw [map_sub, G.d_z, G.d_z, sub_self, G.leibniz, G.d_W_pow, mul_zero, zero_add, map_pow] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ (G.W_nonzero i))

theorem step_bound (i n : ℕ) : ‖G.step i n‖ ≤ ‖G.e (G.W i)‖ + 1 := by
  refine (G.horizontal _ (fun j ↦ G.d_step i j n)).trans ?_
  rw [step, map_sub, map_mul]
  refine (norm_sub_le ..).trans (add_le_add ?_ (G.bounded i n))
  have h := norm_mul_le_of_le (G.bounded i (n + 1)) (le_refl ‖G.e (G.W i)‖)
  rwa [one_mul] at h

/-- These coefficients tend to zero on the *whole* annulus. -/
def h (i n : ℕ) : A := G.π ^ n * G.step i n

theorem difference_chart (i n : ℕ) : G.z i (n + 1) - G.z i n = G.h i n * G.u i ^ n := by
  rw [G.difference, h, W, mul_pow]
  ac_rfl

theorem null [NormOneClass A] (i : ℕ) : Tendsto (G.h i) atTop (𝓝 0) := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) G.small).mul_const
    (‖G.e (G.W i)‖ + 1)
  rw [zero_mul] at ht
  exact squeeze_zero_norm (fun n ↦ norm_mul_le_of_le (norm_pow_le G.π n) (G.step_bound i n)) ht

theorem square_bound [CharP K 2] (i n : ℕ) : ‖G.v i n ^ 2‖ ≤ 1 := by
  refine (G.horizontal _ ?_).trans ?_
  · intro j
    rw [sq, G.leibniz, CharTwo.add_self_eq_zero]
  rw [map_pow]
  exact (norm_pow_le' _ (by decide : 0 < 2)).trans (pow_le_one₀ (norm_nonneg _) (G.bounded i n))

theorem unbounded (i : ℕ) (C : ℝ) : ∃ n, C < ‖G.v i n‖ := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (G.W_small i)).const_mul C
  rw [mul_zero] at ht
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds zero_lt_one)).exists
  refine ⟨n, lt_of_not_ge fun hle ↦ ?_⟩
  have h := norm_mul_le_of_le ((G.deriv_le i _).trans hle) (norm_pow_le (G.ρ (G.W i)) n)
  rw [W, G.diagonal, norm_one] at h
  exact hn.not_ge h

open TauCeti TauCeti.ValuationSpectrum TauCeti.Huber

variable [IsTateRing A]

include G in
/-- The coefficient variables give an unbounded family of power-bounded elements. -/
theorem not_uniform [CharP K 2] : ¬IsUniform A := by
  intro h
  obtain ⟨π, hπ⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  obtain ⟨C, hC⟩ := hπ.isBounded_iff_forall_norm_le.mp h.isBounded_setOf_isPowerBounded
  obtain ⟨n, hn⟩ := G.unbounded 0 C
  exact hn.not_ge (hC (G.v 0 n) (IsPowerBounded.of_pow (by decide : 2 ≠ 0)
    (IsPowerBounded.of_norm_le_one (G.square_bound 0 n))))

/-- Every presentation has a nonnoetherian stalk at the outer evaluation.
The statement requires only pointwise coordinate bounds and identities. -/
theorem not_noetherian [NormOneClass A] [CompleteSpace K] [IsUltrametricDist K]
    (P : PairOfDefinition A) {Ap : Subring A}
    (hAp : ∀ ⦃a⦄, a ∈ Ap → IsPowerBounded a) :
    ¬IsNoetherianRing ((presentationLimitPresheafInCommRingCat P Ap).stalk
      (point hAp G.ρ G.continuous_scalar)) := by
  refine nonnoetherian_stalk_of_derivations P hAp G.ρ G.continuous_scalar
    G.d G.continuous_deriv G.leibniz G.u G.unitDisc G.z G.h G.null G.difference_chart
    G.scalar_limit ?_ ?_
  · intro i n
    rw [G.d_z, ite_eq_left rfl]
  · intro i j hij n
    rw [G.d_z, ite_eq_right hij.ne]

end Coordinates
end ScottishThirty
