module

public import LocalPerfectoid.Shared.SparseRetraction
public import LocalPerfectoid.Shared.SparseElements
public import LocalPerfectoid.Shared.SparseShift
import Mathlib.Tactic.Ring

/-!
# Inner charts of the sparse algebra

Positive Z-degree terms admit factorizations with an arbitrarily large
positive power of P or Q, uniformly bounded remaining factors, and a
nonnegative integral power of the bounded chart coordinate. This forces
their images to vanish on each corresponding inner chart.
-/

@[expose] public section

noncomputable section
namespace LocalPerfectoid.Sparse

open TauCeti.Huber TauCeti.Perfectoid Filter Topology
open scoped Pointwise

variable {p : ℕ} [Fact p.Prime] {F : Type*} [NontriviallyNormedField F]
  {E : Type*} [CommRing E] [TopologicalSpace E] [IsTopologicalRing E] [T2Space E]

private theorem vanish_of_factors {R : Type*} [NormedCommRing R] [IsTateRing R]
    (f : R →+* E) (hf : Continuous f) {r u x : R}
    (hr : IsUnit (f r)) (hn : IsTopologicallyNilpotent (f r))
    (hu : IsPowerBounded (f u * ↑hr.unit⁻¹))
    (h : ∀ N : ℕ, ∃ (w : R) (k : ℕ), ‖w‖ = ‖x‖ ∧ x * r^k = r^N * (w * u^k)) :
    f x = 0 := by
  obtain ⟨π, hπ⟩ := IsTateRing.exists_isPseudoUniformizer (A := R)
  have hb := (isBounded_closedBall_zero (R := R) ‖x‖).image_of_isPseudoUniformizer
    hπ hf.continuousAt
  have hprod := hb.mul (isPowerBounded_iff.mp hu)
  apply (tendsto_const_nhds_iff (l := atTop (α := ℕ))).mp
  refine tendsto_def.mpr fun U hU => ?_
  obtain ⟨V,hV,hVU⟩ := isBounded_iff.mp hprod U hU
  filter_upwards [hn.eventually_mem hV] with N hN
  obtain ⟨w,k,hw,he⟩ := h N
  have eq : f x = f r ^ N * (f w * (f u * ↑hr.unit⁻¹) ^ k) := by
    have hmap := congrArg f he
    simp only [map_mul, map_pow] at hmap
    apply (hr.pow k).mul_right_cancel
    rw [hmap, mul_assoc (f r ^ N), mul_assoc (f w), ← mul_pow, mul_assoc (f u),
      hr.val_inv_mul, mul_one]
  change f x ∈ U
  rw [eq]
  exact hVU (Set.mul_mem_mul hN (Set.mul_mem_mul
    (Set.mem_image_of_mem _ (mem_closedBall_zero_iff.mpr hw.le)) (Set.mem_range_self k)))

namespace Coords

variable (A : Coords F p)

/-- Every allowed positive-degree term admits arbitrary integral P shifts. -/
theorem factor_P (s : Bool) {t : Term F} (ht : A.allowed t) (hd : 0 < t.d) (N : ℕ) :
    ∃ (w : Term F) (k : ℕ), A.allowed w ∧ w.c = t.c ∧
      A.value t * A.P.val 1 ^ k =
        A.P.val 1 ^ N * (A.value w * (A.P.val 1 * A.X.val (if s then 1 else -1)) ^ k) := by
  obtain ⟨hc, hm, _, hi, _, he⟩ := A.allowed_grid (Fact.out : p.Prime).two_le ht
  obtain ⟨k, hk⟩ := integral_shift (Fact.out : p.Prime).two_le he hd hm hi s N
  refine ⟨⟨t.c, t.m - N, t.n, t.i - k * (if s then 1 else -1), t.j, t.d⟩, k,
    ⟨hc, hk, ht.2.2⟩, rfl, ?_⟩
  simp only [value, coeff, mul_pow]
  rw [← A.P.sub_nat_mul_pow hm N, ← A.X.sub_mul_signed_pow hi k s]
  ring

/-- Every allowed positive-degree term admits arbitrary integral Q shifts. -/
theorem factor_Q (s : Bool) {t : Term F} (ht : A.allowed t) (hd : 0 < t.d) (N : ℕ) :
    ∃ (w : Term F) (k : ℕ), A.allowed w ∧ w.c = t.c ∧
      A.value t * A.Q.val 1 ^ k =
        A.Q.val 1 ^ N * (A.value w * (A.Q.val 1 * A.Y.val (if s then 1 else -1)) ^ k) := by
  obtain ⟨hc, _, hn, _, hj, he⟩ := A.allowed_grid (Fact.out : p.Prime).two_le ht
  obtain ⟨k, hk⟩ := integral_shift (Fact.out : p.Prime).two_le he hd hn hj s N
  refine ⟨⟨t.c, t.m, t.n - N, t.i, t.j - k * (if s then 1 else -1), t.d⟩, k,
    ⟨hc, ht.2.1, hk⟩, rfl, ?_⟩
  simp only [value, coeff, mul_pow]
  rw [← A.Q.sub_nat_mul_pow hn N, ← A.Y.sub_mul_signed_pow hj k s]
  ring

variable [IsUltrametricDist F] (M : A.Model)

include M

/-- Positive degree vanishes on the inner P chart of either sign. -/
theorem vanish_P (s : Bool) (f : A.ring →+* E) (hf : Continuous f)
    (hu : IsUnit (f A.elP)) (hn : IsTopologicallyNilpotent (f A.elP))
    (hx : IsPowerBounded (f (A.elX s) * ↑hu.unit⁻¹))
    {t : Term F} (ht : A.allowed t) (hd : 0 < t.d)
    (x : A.ring) (he : (x : F) = A.value t) : f x = 0 := by
  let _ := A.tate M.param
  apply vanish_of_factors f hf hu hn hx
  intro N
  obtain ⟨w,k,hw,hc,hwk⟩ := A.factor_P s ht hd N
  refine ⟨⟨_, A.polynomials.le_topologicalClosure (A.finite_term hw)⟩, k, ?_, ?_⟩
  · change ‖A.value w‖ = ‖(x:F)‖
    rw [he, M.norms.norm_value w (A.allowed_grid (Fact.out : p.Prime).two_le hw),
      M.norms.norm_value t (A.allowed_grid (Fact.out : p.Prime).two_le ht), hc]
  · apply Subtype.ext
    simp only [Subring.coe_mul, Subring.coe_pow, he, coe_elP, coe_elX]
    exact hwk

/-- Positive degree vanishes on the inner Q chart of either sign. -/
theorem vanish_Q (s : Bool) (f : A.ring →+* E) (hf : Continuous f)
    (hu : IsUnit (f A.elQ)) (hn : IsTopologicallyNilpotent (f A.elQ))
    (hy : IsPowerBounded (f (A.elY s) * ↑hu.unit⁻¹))
    {t : Term F} (ht : A.allowed t) (hd : 0 < t.d)
    (x : A.ring) (he : (x : F) = A.value t) : f x = 0 := by
  let _ := A.tate M.param
  apply vanish_of_factors f hf hu hn hy
  intro N
  obtain ⟨w,k,hw,hc,hwk⟩ := A.factor_Q s ht hd N
  refine ⟨⟨_, A.polynomials.le_topologicalClosure (A.finite_term hw)⟩, k, ?_, ?_⟩
  · change ‖A.value w‖ = ‖(x:F)‖
    rw [he, M.norms.norm_value w (A.allowed_grid (Fact.out : p.Prime).two_le hw),
      M.norms.norm_value t (A.allowed_grid (Fact.out : p.Prime).two_le ht), hc]
  · apply Subtype.ext
    simp only [Subring.coe_mul, Subring.coe_pow, he, coe_elQ, coe_elY]
    exact hwk

end Coords
end LocalPerfectoid.Sparse

