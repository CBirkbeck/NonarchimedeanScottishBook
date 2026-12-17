module

public import LocalPerfectoid.Questions.Q02.BinomialCarry
public import LocalPerfectoid.Questions.Q02.CarryEstimate

/-!
# Projecting away the newest torus coordinate

In the expansion X = x + y modulo p, the newest coordinate has degrees
1 in x and 1-p in y, in units of the chosen fractional exponent. The
multiplier A involves only older coordinates. We use only the vanishing
of the projection on terms of nonzero degree in this coordinate.

For negative powers we iterate the inverse relation on the newest variable,
retaining a bound for the remainder. There is no generalised binomial series
or exchange of infinite sums. The estimates also apply when p = 0 in D.
-/

@[expose] public section
namespace ScottishBook.Question02.Carry
open IsUltrametricDist

variable {D F : Type*} [NormedCommRing D] [NormOneClass D] [IsUltrametricDist D]
  [NormedAddCommGroup F] [IsUltrametricDist F] {p : ℕ}

omit [NormOneClass D] [IsUltrametricDist D] in
private theorem integral_mul {x y : D} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖x * y‖ ≤ 1 :=
  (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hy).trans hx)

omit [IsUltrametricDist D] in
private theorem integral_pow {x : D} (hx : ‖x‖ ≤ 1) (n : ℕ) : ‖x ^ n‖ ≤ 1 :=
  (_root_.norm_pow_le _ n).trans (pow_le_one₀ (norm_nonneg _) hx)

theorem integral_lipschitz {x y : D} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (n : ℕ) :
    ‖x ^ n - y ^ n‖ ≤ ‖x - y‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, show x ^ n * x - y ^ n * y = (x ^ n - y ^ n) * x + y ^ n * (x - y) by
    ring]
    exact (norm_add_le_max _ _).trans (max_le
      ((norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hx).trans ih))
      ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (integral_pow hy n))))

/-- The degree test only concerns the finite untwisted binomial expansion. -/
theorem positive_projection (hp : 0 < p) (P : D →+ F) (hP : ∀ x, ‖P x‖ ≤ ‖x‖)
    {A X x y : D} (hA : ‖A‖ ≤ 1) (hX : ‖X‖ ≤ 1) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (he : ‖X - (x + y)‖ ≤ ‖(p : D)‖) {m : ℕ} (hm : 0 < m)
    (hdegree : ∀ j ≤ m, m ≠ p * j → P (A * (y ^ j * x ^ (m - j))) = 0) :
    ‖P (A * X ^ m)‖ ≤ ‖(p : D)‖ := by
  have he' : ‖P (A * X ^ m) - P (A * (y + x) ^ m)‖ ≤ ‖(p : D)‖ := by
    rw [← map_sub, ← mul_sub, add_comm y x]
    apply (hP _).trans
    apply (norm_mul_le _ _).trans
    apply (mul_le_of_le_one_left (norm_nonneg _) hA).trans
    exact (integral_lipschitz hX ((norm_add_le_max _ _).trans (max_le hx hy)) m).trans he
  suffices H : ‖P (A * (y + x) ^ m)‖ ≤ ‖(p : D)‖ by
    simpa using triangle (z := (0 : F)) he' (by simpa using H)
  rw [add_pow, Finset.mul_sum, map_sum]
  refine norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun j hj ↦ ?_
  rw [← mul_assoc]
  by_cases h : m = p * j
  · have hj' : 0 < j := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at h; omega
    obtain ⟨b, hb⟩ := BinomialCarry.constant_term_vanishes p j hp hj'
    rw [show m.choose j = p * b from h.symm ▸ hb, Nat.cast_mul]
    apply (hP _).trans
    apply (norm_mul_le _ _).trans
    apply (mul_le_of_le_one_left (norm_nonneg _) (integral_mul hA
      (integral_mul (integral_pow hy j) (integral_pow hx (m - j))))).trans
    exact (norm_mul_le _ _).trans (mul_le_of_le_one_right
      (norm_nonneg _) (norm_natCast_le_one D b))
  · rw [mul_comm _ (↑(m.choose j) : D), ← nsmul_eq_mul, map_nsmul,
      hdegree j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) h, smul_zero, norm_zero]
    exact norm_nonneg _

omit [IsUltrametricDist D] in
/-- Write V for the inverse of X, and u for the inverse of the original x.
The input is the inverse relation V = u - u y V modulo p. In particular
all finite terms include a positive power of u. -/
theorem negative_projection (p : ℕ) (P : D →+ F) (hP : ∀ x, ‖P x‖ ≤ ‖x‖)
    {A V u y : D} (hA : ‖A‖ ≤ 1) (hV : ‖V‖ ≤ 1) (hu : ‖u‖ ≤ 1) (hy : ‖y‖ < 1)
    (he : ‖V - (u - u * y * V)‖ ≤ ‖(p : D)‖)
    (hdegree : ∀ (k j : ℕ), 0 < k → P (A * u ^ k * y ^ j) = 0)
    (m : ℕ) : ‖P (A * V ^ (m + 1))‖ ≤ ‖(p : D)‖ := by
  have H (n : ℕ) : ∀ k j : ℕ, 0 < n + k →
      ‖P (A * u ^ k * y ^ j * V ^ n)‖ ≤ ‖(p : D)‖ := by
    induction n with
    | zero =>
      intro k j hk
      rw [pow_zero, mul_one, hdegree k j (by omega), norm_zero]
      exact norm_nonneg _
    | succ n ih =>
      have step (k j : ℕ) :
          ‖P (A * u ^ k * y ^ j * V ^ (n + 1))‖ ≤
            max ‖(p : D)‖ ‖P (A * u ^ (k + 1) * y ^ (j + 1) * V ^ (n + 1))‖ := by
        let L := A * u ^ k * y ^ j * V ^ n
        have hL : ‖L‖ ≤ 1 := integral_mul
          (integral_mul (integral_mul hA (integral_pow hu k)) (integral_pow hy.le j))
          (integral_pow hV n)
        have hid : A * u ^ k * y ^ j * V ^ (n + 1) =
            L * (V - (u - u * y * V)) + (A * u ^ (k + 1) * y ^ j * V ^ n -
              A * u ^ (k + 1) * y ^ (j + 1) * V ^ (n + 1)) := by
          dsimp [L]
          simp only [pow_succ]
          ring
        rw [hid, map_add, map_sub, sub_eq_add_neg (P _)]
        apply (norm_add_le_max _ _).trans
        refine max_le (le_max_of_le_left ((hP _).trans ((norm_mul_le _ _).trans
          ((mul_le_of_le_one_left (norm_nonneg _) hL).trans he)))) ?_
        exact (norm_add_le_max _ _).trans
          (max_le_max (ih (k + 1) j (by omega)) (norm_neg _).le)
      intro k j _
      by_contra! h
      -- A value strictly above the error bound persists as j increases.
      have mono (i : ℕ) :
          ‖P (A * u ^ k * y ^ j * V ^ (n + 1))‖ ≤
            ‖P (A * u ^ (k + i) * y ^ (j + i) * V ^ (n + 1))‖ := by
        induction i with
        | zero => exact le_rfl
        | succ i ih' =>
          exact (le_max_iff.mp (ih'.trans (step (k + i) (j + i)))).resolve_left h.not_ge
      obtain ⟨i, hi⟩ := exists_pow_lt_of_lt_one ((norm_nonneg _).trans_lt h) hy
      apply hi.not_ge
      apply (mono i).trans
      apply (hP _).trans
      apply (norm_mul_le _ _).trans
      apply (mul_le_of_le_one_right (norm_nonneg _) (integral_pow hV _)).trans
      apply (norm_mul_le _ _).trans
      apply (mul_le_of_le_one_left (norm_nonneg _) (integral_mul hA (integral_pow hu _))).trans
      exact (_root_.norm_pow_le _ _).trans
        (pow_le_pow_of_le_one (norm_nonneg _) hy.le (by omega))
  simpa using H (m + 1) 0 0 (by omega)

omit [IsUltrametricDist D] [NormOneClass D] in
/-- The inverse estimate follows directly from the same additive error. -/
theorem inverse_error {X V u x y : D} (hX : X * V = 1) (hx : x * u = 1)
    (hV : ‖V‖ ≤ 1) (hu : ‖u‖ ≤ 1) :
    ‖V - (u - u * y * V)‖ ≤ ‖X - (x + y)‖ := by
  have H : V - (u - u * y * V) = -(u * V) * (X - (x + y)) := by
    calc
      _ = x * u * V - (u * (X * V) - u * y * V) := by rw [hx, hX, one_mul, mul_one]
      _ = _ := by ring
  rw [H]
  apply (norm_mul_le _ _).trans
  exact mul_le_of_le_one_left (norm_nonneg _) (by rw [norm_neg]; exact integral_mul hu hV)

end ScottishBook.Question02.Carry
end
