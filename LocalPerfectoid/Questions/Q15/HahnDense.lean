module

public import LocalPerfectoid.Questions.Q15.HahnPerfect
import Mathlib.Tactic.Ring

/-! # The fraction field of the series with bounded support -/

@[expose] public section
noncomputable section
namespace ScottishFifteen.Hahn
open HahnSeries Metric
open scoped Hahn

variable (k : Type) [Field k]

/-- Series whose supports are bounded above, allowing infinite supports. -/
def B : Subring (HahnSeries ℝ k) where
  carrier := {z | BddAbove z.support}
  zero_mem' := by change BddAbove _; rw [support_zero]; exact bddAbove_empty
  one_mem' := by change BddAbove _; rw [support_one]; exact bddAbove_singleton
  neg_mem' {x} hx := BddAbove.mono (support_neg_subset x) hx
  add_mem' {x y} hx hy := BddAbove.mono (support_add_subset x y) (BddAbove.union hx hy)
  mul_mem' := by
    rintro x y ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a + b, ?_⟩
    intro r hr
    obtain ⟨i, hi, j, hj, rfl⟩ := support_mul_subset hr
    exact add_le_add (ha hi) (hb hj)

/-- Fractions with bounded numerator and denominator. -/
def L : Subfield (HahnSeries ℝ k) where
  carrier := {z | ∃ x : HahnSeries ℝ k, x ≠ 0 ∧ x ∈ B k ∧ x * z ∈ B k}
  zero_mem' := ⟨1, one_ne_zero, (B k).one_mem, by rw [mul_zero]; exact (B k).zero_mem⟩
  one_mem' := ⟨1, one_ne_zero, (B k).one_mem, by rw [mul_one]; exact (B k).one_mem⟩
  neg_mem' := by
    rintro z ⟨x, hx, xB, xz⟩
    exact ⟨x, hx, xB, by rw [mul_neg]; exact (B k).neg_mem xz⟩
  add_mem' := by
    rintro z w ⟨x, hx, xB, xz⟩ ⟨y, hy, yB, yw⟩
    refine ⟨x * y, mul_ne_zero hx hy, (B k).mul_mem xB yB, ?_⟩
    rw [show x * y * (z + w) = (x * z) * y + x * (y * w) by ring]
    exact (B k).add_mem ((B k).mul_mem xz yB) ((B k).mul_mem xB yw)
  mul_mem' := by
    rintro z w ⟨x, hx, xB, xz⟩ ⟨y, hy, yB, yw⟩
    refine ⟨x * y, mul_ne_zero hx hy, (B k).mul_mem xB yB, ?_⟩
    rw [mul_mul_mul_comm]
    exact (B k).mul_mem xz yw
  inv_mem' := by
    rintro z ⟨x, hx, xB, xz⟩
    by_cases hz : z = 0
    · rw [hz, inv_zero]
      exact ⟨x, hx, xB, by rw [mul_zero]; exact (B k).zero_mem⟩
    exact ⟨x * z, mul_ne_zero hx hz, xz, by rw [mul_inv_cancel_right₀ hz]; exact xB⟩

variable {k}

theorem mem_L {z : HahnSeries ℝ k} :
    z ∈ L k ↔ ∃ x : HahnSeries ℝ k, x ≠ 0 ∧ BddAbove x.support ∧ BddAbove (x * z).support :=
  Iff.rfl

theorem mem_L_of_bdd {z : HahnSeries ℝ k} (hz : BddAbove z.support) : z ∈ L k :=
  ⟨1, one_ne_zero, (B k).one_mem, by rw [one_mul]; exact hz⟩

theorem single_mem_L (r : ℝ) (a : k) : single r a ∈ L k :=
  mem_L_of_bdd (BddAbove.mono support_single_subset bddAbove_singleton)

theorem trunc_mem_L (x : HahnSeries ℝ k) (r : ℝ) : truncLT r x ∈ L k := by
  apply mem_L_of_bdd
  rw [support_truncLT]
  exact ⟨r, fun _ h ↦ h.2.le⟩

variable (k)

theorem dense_L : Dense (L k : Set (HahnSeries ℝ k)) := by
  rw [Metric.dense_iff]
  intro x ε hε
  have hp := half_pos hε
  refine ⟨truncLT (-Real.log (ε / 2)) x, mem_ball.mpr ?_, trunc_mem_L _ _⟩
  refine lt_of_le_of_lt (ball_of_agree _ _ hp.le ?_) (half_lt_self hε)
  intro t ht
  exact coeff_truncLT_of_lt (lt_neg.mpr (Real.log_lt_iff_lt_exp hp |>.mpr ht)) _

@[instance_reducible] def instNontriviallyNormedFieldL : NontriviallyNormedField (L k) := by
  let x := single (-1 : ℝ) (1 : k)
  have h : 1 < ‖x‖ := by
    change 1 < size x
    rw [size_ne (single_ne_zero one_ne_zero), order_single one_ne_zero, neg_neg]
    exact Real.one_lt_exp_iff.mpr one_pos
  exact { non_trivial := ⟨⟨x, single_mem_L _ _⟩, h⟩ }

variable (p : ℕ) [hp : Fact p.Prime]

theorem char_L (k : Type) [Field k] [CharP k p] : CharP (L k) p := by
  have := characteristic p k
  exact (CharP.charP_iff_prime_eq_zero hp.out).mpr
    (Subtype.ext (CharP.cast_eq_zero (HahnSeries ℝ k) p))

end ScottishFifteen.Hahn
end
