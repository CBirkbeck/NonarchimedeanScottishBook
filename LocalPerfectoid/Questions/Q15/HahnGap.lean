module
public import Mathlib.RingTheory.HahnSeries.Multiplication
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-! # A Hahn series with increasingly long gaps

Its product by any nonzero Hahn series of bounded support still has support
unbounded above. In particular it cannot lie in the fraction field of the
subring consisting of the series with bounded support.
-/

@[expose] public section
namespace ScottishFifteen
open HahnSeries

noncomputable section

/-- The series with coefficient one at each natural square and zero elsewhere. -/
def gap (k : Type) [Field k] : HahnSeries ℝ k := by
  classical
  let s (n : ℕ) := (n : ℝ) ^ 2
  refine ⟨fun a ↦ if a ∈ Set.range s then 1 else 0, ?_⟩
  have hm : Monotone s := fun _ _ h ↦ pow_le_pow_left₀ (by exact Nat.cast_nonneg _)
    (Nat.cast_le.mpr h) 2
  simpa [Set.image_univ, Function.support] using!
    (Set.isPWO_of_wellQuasiOrderedLE (Set.univ : Set ℕ)).image_of_monotone hm

variable {k : Type} [Field k]

private lemma gap_support (u : ℝ) :
    u ∈ (gap k).support ↔ ∃ m : ℕ, (m : ℝ) ^ 2 = u := by
  classical
  simp [gap, Set.mem_range]

/-- The leading coefficient recurs in the product at sufficiently late squares. -/
lemma gap_coeff (x : HahnSeries ℝ k) (hx : x ≠ 0) {M : ℝ} (hM : M ∈ upperBounds x.support)
    {n : ℕ} (hn : M - x.order < n) :
    (x * gap k).coeff (x.order + (n : ℝ) ^ 2) = x.coeff x.order := by
  classical
  have ho : x.order ∈ x.support := by simp [mem_support, hx]
  rw [HahnSeries.coeff_mul, Finset.sum_eq_single_of_mem (x.order, (n : ℝ) ^ 2)]
  · have hc : (n : ℝ) ^ 2 ∈ Set.range (fun n : ℕ ↦ (n : ℝ) ^ 2) := ⟨n, rfl⟩
    simp only [gap, ite_eq_left hc, mul_one]
  · exact Finset.mem_antidiagonal.mpr ⟨ho, (gap_support _).mpr ⟨n, rfl⟩, rfl⟩
  · rintro ⟨a, b⟩ h hab
    obtain ⟨ha, hb, he⟩ := Finset.mem_antidiagonal.mp h
    change a + b = x.order + (n : ℝ) ^ 2 at he
    obtain ⟨m, hm⟩ := (gap_support _).mp hb
    change (m : ℝ) ^ 2 = b at hm
    subst b
    have ha' := order_le_of_coeff_ne_zero ((x.mem_support _).mp ha)
    have ha'' := hM ha
    change x.order ≤ a at ha'
    change a ≤ M at ha''
    exfalso
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · have hs : (m : ℝ) + 1 ≤ n := by exact_mod_cast hlt
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    · exact hab (Prod.ext (add_right_cancel he) rfl)
    · have hs : (n : ℝ) < m := by exact_mod_cast hgt
      nlinarith [Nat.cast_nonneg (α := ℝ) n]

theorem gap_unbounded (x : HahnSeries ℝ k) (hx : x ≠ 0) (h : BddAbove x.support) :
    ¬BddAbove (x * gap k).support := by
  obtain ⟨M, hM⟩ := h
  rintro ⟨L, hL⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (max (M - x.order) (L - x.order))
  obtain ⟨hm, hl⟩ := max_lt_iff.mp hn
  have hs : x.order + (n : ℝ) ^ 2 ∈ (x * gap k).support := by
    rw [mem_support, gap_coeff x hx hM hm]
    simpa using hx
  have hle : (n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow (by decide) n
  linarith [hL hs]

end
end ScottishFifteen
