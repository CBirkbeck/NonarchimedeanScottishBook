module

public import LocalPerfectoid.Questions.Q02.CoefficientShift
public import LocalPerfectoid.Questions.Q02.BoundedLift

/-!
# The disc and annulus calculations on coefficients

On the annulus, dividing by sufficiently many copies of the parameter
makes the inner norm dominate. On the disc, clearing negative powers of
the parameter on each monomial is enough. Both arguments take place in
the original coefficient rings, before adjoining any series variable.
-/

@[expose] public section
noncomputable section
namespace ScottishBook.Question02.Graph

open ScottishBook.Question02.Carry
variable {R T : Type*} [NormedCommRing R] [NormedCommRing T]

/-- The part of T obtained by inverting a single element of the image. -/
def cleared (φ : R →+* T) (u : R) : Subring T where
  carrier := {a | ∃ n : ℕ, a * φ u ^ n ∈ φ.range}
  zero_mem' := ⟨0, by simp⟩
  one_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro a b ⟨m, hm⟩ ⟨n, hn⟩
    have h : φ u ∈ φ.range := ⟨u, rfl⟩
    refine ⟨m + n, ?_⟩
    rw [add_mul, pow_add, ← mul_assoc, mul_comm (φ u ^ m), ← mul_assoc]
    exact φ.range.add_mem (φ.range.mul_mem hm (φ.range.pow_mem h n))
      (φ.range.mul_mem hn (φ.range.pow_mem h m))
  neg_mem' := by
    rintro a ⟨m, hm⟩
    exact ⟨m, by rw [neg_mul]; exact φ.range.neg_mem hm⟩
  mul_mem' := by
    rintro a b ⟨m, hm⟩ ⟨n, hn⟩
    refine ⟨m + n, ?_⟩
    rw [pow_add, mul_mul_mul_comm]
    exact φ.range.mul_mem hm hn

theorem cleared_image (φ : R →+* T) (u b : R) : φ b ∈ cleared φ u :=
  ⟨0, by rw [pow_zero, mul_one]; exact ⟨b, rfl⟩⟩

theorem dense_cleared {K ι : Type*} [NontriviallyNormedField K]
    [NormedSpace K R] [NormedAlgebra K T] {z : ι → T} (hz : GaussFamily K z)
    (φ : R →+* T) (hφ : ∀ (a : K) (x : R), φ (a • x) = a • φ x) (u : R)
    (h : ∀ i, ∃ (n : ℕ) (b : R), φ b = z i * φ u ^ n) :
    Dense (cleared φ u : Set T) := by
  apply Metric.dense_iff.mpr
  intro d ε hε
  obtain ⟨s, a, -, he⟩ := hz d _ (half_pos hε)
  refine ⟨∑ i ∈ s, a i • z i, ?_, (cleared φ u).sum_mem ?_⟩
  · rw [Metric.mem_ball, dist_comm, dist_eq_norm]
    exact he.trans_lt (half_lt_self hε)
  · intro i _
    obtain ⟨n, b, hb⟩ := h i
    exact ⟨n, a i • b, by rw [hφ, hb, smul_mul_assoc]⟩

variable [NormOneClass T] [NormMulClass T] {φ : R →+* T} {u : R}

/-- Isometry of the disc inclusion controls the lift without loss. -/
def discShift (hf : ∀ x, ‖φ x‖ = ‖x‖) (hu : IsUnit (φ u))
    (hn : ‖φ u‖ = 1) (hd : Dense (cleared φ u : Set T)) : Shift φ 1 u where
  W := cleared φ u
  r := ↑hu.unit⁻¹
  dense := hd
  maps := cleared_image φ u
  unit := hu
  fraction := by rw [map_one]; exact hu.unit.mul_inv
  num := by rw [map_one, norm_one]
  den := hn
  shift := by
    rintro a ⟨n, b, hb⟩
    refine ⟨n, b, ?_, ?_⟩
    · rw [← hf, hb, norm_mul, norm_pow, hn, one_pow, mul_one]
    · rw [hb, mul_assoc, ← mul_pow, show φ u * ↑hu.unit⁻¹ = 1 from hu.unit.mul_inv,
        one_pow, mul_one]

/-- The outer endpoint need only be multiplicative. -/
structure Endpoints (φ : R →+* T) (u : R) where
  outer : R → ℝ
  nonneg : ∀ x, 0 ≤ outer x
  mul : ∀ x y, outer (x * y) = outer x * outer y
  norm_eq : ∀ x, ‖x‖ = max ‖φ x‖ (outer x)
  outer_gt : 1 < outer u
  inner : ‖φ u‖ = 1
  unit : IsUnit u
  inj : Function.Injective φ
  dense : DenseRange φ

namespace Endpoints
variable (E : Endpoints φ u)

omit [NormOneClass T] [NormMulClass T] in
theorem mul_pow_outer (b : R) (n : ℕ) : E.outer (b * u ^ n) = E.outer b * E.outer u ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ← mul_assoc, E.mul, ih, mul_assoc, pow_succ]

include E in
theorem powMul : IsPowMul (norm : R → ℝ) := by
  intro x n hn
  have hm : E.outer (x ^ n) = E.outer x ^ n := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases h : n = 0
      · simp [h]
      · rw [pow_succ, E.mul, ih (by omega), pow_succ]
  rw [E.norm_eq, E.norm_eq x, map_pow, norm_pow, hm]
  exact (max_pow_of_nonneg (norm_nonneg _) (E.nonneg x) n).symm

/-- Dividing by u repeatedly decreases precisely the outer norm.
In particular the exponent can depend on the entire coefficient. -/
def annulusShift (E : Endpoints φ u) : Shift φ u 1 where
  W := φ.range
  r := φ u
  dense := E.dense
  maps b := ⟨b, rfl⟩
  unit := by simp
  fraction := by simp
  num := E.inner.le
  den := by rw [map_one, norm_one]
  shift := by
    rintro _ ⟨c, rfl⟩
    by_cases h : φ c = 0
    · exact ⟨0, 0, by simp, by simp [h]⟩
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (E.outer c / ‖φ c‖) E.outer_gt
    let b := c * (↑E.unit.unit⁻¹ : R) ^ n
    have hb : b * u ^ n = c := by
      dsimp only [b]
      rw [mul_assoc, ← mul_pow,
        show (↑E.unit.unit⁻¹ : R) * u = 1 from E.unit.unit.inv_mul, one_pow, mul_one]
    have he : φ b * φ u ^ n = φ c := by rw [← map_pow, ← map_mul, hb]
    refine ⟨n, b, ?_, he⟩
    rw [E.norm_eq, max_le_iff]
    constructor
    · have hh := congrArg norm he
      rw [norm_mul, norm_pow, E.inner, one_pow, mul_one] at hh
      exact hh.le
    · have ht := (div_lt_iff₀ (norm_pos_iff.mpr h)).mp hn
      rw [← hb, E.mul_pow_outer] at ht
      rw [hb, mul_comm (E.outer u ^ n)] at ht
      exact (lt_of_mul_lt_mul_right ht (pow_nonneg (by linarith [E.outer_gt]) n)).le

end Endpoints
end ScottishBook.Question02.Graph
end
end
