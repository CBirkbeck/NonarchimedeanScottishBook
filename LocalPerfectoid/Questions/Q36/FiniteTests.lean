module

public import LocalPerfectoid.Questions.Q36.Additive

/-!
# Finite coefficient tables for Problem 36

An n by n matrix over the prime field lists the coefficients of n
additive terms, in ascending powers of the parameter. The witness to a
strict inequality can be chosen at every sufficiently large size.
-/

@[expose] public section
noncomputable section
open Polynomial Filter

namespace ScottishBookTame

variable {K : Type} [NormedField K]

private theorem denominators (x : K) (s : Finset ℕ)
    (a : ℕ → Subfield.closure ({x} : Set K)) :
    ∃ d : K, d ≠ 0 ∧ d ∈ Subring.closure ({x} : Set K) ∧
      ∀ i ∈ s, d * (a i : K) ∈ Subring.closure ({x} : Set K) := by
  let R := Subring.closure ({x} : Set K)
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, R.one_mem, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨d, hd, hdR, ha⟩ := ih
    obtain ⟨y, hy, z, hz, he⟩ := Subfield.mem_closure_iff.mp (a i).property
    by_cases h : z = 0
    · refine ⟨d, hd, hdR, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [← he, h, div_zero, mul_zero]
        exact R.zero_mem
      · exact ha j hj
    · refine ⟨d * z, mul_ne_zero hd h, R.mul_mem hdR hz, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [mul_assoc, ← he, mul_div_cancel₀ _ h]
        exact R.mul_mem hdR hy
      · rw [mul_comm d, mul_assoc]
        exact R.mul_mem hz (ha j hj)

variable (p : ℕ) [Fact p.Prime] [CharP K p]

private theorem table_poly (x y : K) (hy : y ∈ Subring.closure ({x} : Set K)) :
    ∃ P : (ZMod p)[X], P.eval₂ (ZMod.castHom (dvd_refl p) K) x = y := by
  let f := eval₂RingHom (ZMod.castHom (dvd_refl p) K) x
  exact show y ∈ f.range from
    Subring.closure_le.mpr (Set.singleton_subset_iff.mpr
      (show x ∈ f.range from ⟨X, eval₂_X _ _⟩)) hy

/-- Row i is the coefficient of the i-th Frobenius iterate. -/
def row {n : ℕ} (A : Fin n → Fin n → ZMod p) (i : Fin n) (x : K) : K :=
  ∑ j : Fin n, ZMod.castHom (dvd_refl p) K (A i j) * x ^ (j : ℕ)

/-- Each test quantifies only over finite types. A vanishing row cannot
witness the strict inequality, so zero matrices need no special treatment. -/
def Passes (t x : K) (r : ℝ) (n : ℕ) : Prop :=
  ∃ (A : Fin n → Fin n → ZMod p) (i : Fin n),
    ‖∑ j : Fin n, row p A j x * t ^ (p ^ (j : ℕ))‖ <
      ‖row p A i x‖ * r ^ (p ^ (i : ℕ))

private theorem row_mem {n : ℕ} (A : Fin n → Fin n → ZMod p) (i : Fin n) (x : K) :
    row p A i x ∈ Subfield.closure ({x} : Set K) := by
  let E := Subfield.closure ({x} : Set K)
  refine E.sum_mem fun j _ ↦ E.mul_mem ?_ (E.pow_mem (Subfield.subset_closure rfl) _)
  have h : ∀ z : ZMod p, ZMod.castHom (dvd_refl p) K z ∈ E := by
    intro z
    have he := congrArg (ZMod.castHom (dvd_refl p) K) (ZMod.natCast_zmod_val z)
    rw [map_natCast] at he
    rw [← he]
    exact natCast_mem E _
  exact h _

variable [IsUltrametricDist K] [IsAlgClosed K]

theorem passes_near (t x : K) {r : ℝ} (hr : 0 < r) {n : ℕ} (h : Passes p t x r n) :
    ∃ b : K, IsAlgebraic (Subfield.closure ({x} : Set K)) b ∧ dist t b < r := by
  obtain ⟨A, i, hi⟩ := h
  let E := Subfield.closure ({x} : Set K)
  let a : ℕ → E := fun j ↦ if h : j < n then ⟨row p A ⟨j, h⟩ x, row_mem p A _ x⟩ else 0
  refine (near_algebraic_iff_additive p E t hr).mpr
    ⟨Finset.range n, a, i.val, Finset.mem_range.mpr i.isLt, ?_⟩
  rw [← Fin.sum_univ_eq_sum_range]
  simpa only [a, dite_eq_left (Fin.isLt _), Fin.eta] using hi

/-- A single algebraic approximation in an open ball gives finite tests
at every sufficiently large size, by simultaneous denominator clearing. -/
theorem eventually_passes (t x : K) {r : ℝ} (hr : 0 < r)
    (h : ∃ b : K, IsAlgebraic (Subfield.closure ({x} : Set K)) b ∧ dist t b < r) :
    ∀ᶠ n in atTop, Passes p t x r n := by
  classical
  obtain ⟨s, a, i, hi, hlt⟩ := (near_algebraic_iff_additive p _ t hr).mp h
  obtain ⟨d, hd, _, ha⟩ := denominators x s a
  have H : ∀ j : ℕ, ∃ P : (ZMod p)[X], P.eval₂ (ZMod.castHom (dvd_refl p) K) x =
      if j ∈ s then d * (a j : K) else 0 := by
    intro j
    split
    · exact table_poly p x _ (ha j ‹_›)
    · exact ⟨0, eval₂_zero _ _⟩
  choose P hP using H
  obtain ⟨m, hm⟩ := s.exists_nat_subset_range
  -- Only the rows in the support need to have bounded degree.
  filter_upwards [eventually_ge_atTop m, eventually_gt_atTop (s.sup (fun j ↦ (P j).natDegree))]
    with n hn hdeg
  have hs := hm.trans (Finset.range_mono hn)
  let A (j k : Fin n) : ZMod p := if j.val ∈ s then (P j.val).coeff k.val else 0
  have he (j : Fin n) : row p A j x = if j.val ∈ s then d * (a j.val : K) else 0 := by
    by_cases hj : j.val ∈ s
    · rw [← hP, eval₂_eq_sum_range' _ (lt_of_le_of_lt (Finset.le_sup
        (f := fun k ↦ (P k).natDegree) hj) hdeg), ← Fin.sum_univ_eq_sum_range]
      simp only [row, A, ite_eq_left hj]
    · simp [row, A, hj]
  let k : Fin n := ⟨i, Finset.mem_range.mp (hs hi)⟩
  refine ⟨A, k, ?_⟩
  have heq : (∑ j : Fin n, row p A j x * t ^ (p ^ (j : ℕ))) =
      d * ∑ j ∈ s, (a j : K) * t ^ (p ^ j) := by
    simp_rw [he, ite_mul, zero_mul, mul_assoc]
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ if j ∈ s then d * ((a j : K) * t ^ (p ^ j)) else 0),
      ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr hs, Finset.mul_sum]
  rw [heq, he, ite_eq_left (show k.val ∈ s from hi), norm_mul, norm_mul, mul_assoc]
  exact mul_lt_mul_of_pos_left hlt (norm_pos_iff.mpr hd)

end ScottishBookTame
end
