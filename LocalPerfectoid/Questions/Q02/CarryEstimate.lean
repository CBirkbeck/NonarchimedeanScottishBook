module

public import LocalPerfectoid.Shared.MixedRoots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-!
# The first nonzero term of a corrected root tower

For odd p take the signed substitution w(1 - a) with a₁ = p z/w.
The first two levels of the corrected tower suffice. In particular no
interchange of the limit defining sharp with coefficient extraction is needed.
-/

@[expose] public section
namespace ScottishBook.Question02.Carry

open Filter Topology IsUltrametricDist
open LocalPerfectoid.Mixed

variable {p : ℕ} {R : Type*} [NormedCommRing R] [NormOneClass R]
  [IsUltrametricDist R]

/-- A version of the binomial error retaining the size of both factors.
This applies also to the maximum of two endpoint norms. -/
theorem binomial (hp : p.Prime) {x y : R} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖(x + y) ^ p - (x ^ p + y ^ p)‖ ≤ ‖(p : R)‖ * ‖x‖ * ‖y‖ := by
  rw [add_pow_prime_eq hp, add_sub_cancel_left]
  apply (norm_mul_le _ _).trans
  apply (mul_le_of_le_one_right (norm_nonneg _) ?_).trans
  · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
      (norm_mul_le _ _) (norm_nonneg _))
  refine norm_sum_le_of_forall_le_of_nonneg zero_le_one fun k _ ↦ ?_
  apply (norm_mul_le _ _).trans
  apply (mul_le_of_le_one_right (norm_nonneg _) (norm_natCast_le_one R _)).trans
  apply (norm_mul_le _ _).trans
  exact (mul_le_of_le_one_right (norm_nonneg _)
    ((_root_.norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) hy))).trans
    ((_root_.norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) hx))

private theorem tail (hp : p.Prime) {x : R} (hx : ‖x‖ ≤ 1) :
    ‖(∑ k ∈ Finset.Ioo 0 p, x ^ (k - 1) * (1 : R) ^ (p - k - 1) * ↑(p.choose k / p))
      - 1‖ ≤ ‖x‖ := by
  have h1 : 1 ∈ Finset.Ioo 0 p := Finset.mem_Ioo.mpr ⟨by decide, hp.one_lt⟩
  rw [← Finset.add_sum_erase _ _ h1]
  simp only [Nat.sub_self, pow_zero, one_pow, mul_one, Nat.choose_one_right,
    Nat.div_self hp.pos, Nat.cast_one, add_sub_cancel_left]
  refine norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun k hk ↦ ?_
  obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hk
  have hpos := (Finset.mem_Ioo.mp hmem).1
  apply (norm_mul_le _ _).trans
  apply (mul_le_of_le_one_right (norm_nonneg _) (norm_natCast_le_one R _)).trans
  exact (_root_.norm_pow_le _ _).trans (pow_le_of_le_one (norm_nonneg _) hx (by omega))

/-- Linearisation at 1, with the two error terms kept separate. -/
theorem linearisation (hp : p.Prime) {x : R} (hx : ‖x‖ ≤ 1) :
    ‖(1 + x) ^ p - (1 + (p : R) * x)‖ ≤ max (‖x‖ ^ p) (‖(p : R)‖ * ‖x‖ * ‖x‖) := by
  rw [add_comm (1 : R) x, add_pow_prime_eq hp, one_pow, mul_one]
  let s := ∑ k ∈ Finset.Ioo 0 p, x ^ (k - 1) * (1 : R) ^ (p - k - 1) * ↑(p.choose k / p)
  change ‖x ^ p + 1 + (p : R) * x * s - (1 + (p : R) * x)‖ ≤ _
  rw [show x ^ p + 1 + (p : R) * x * s - (1 + (p : R) * x) = x ^ p + (p : R) * x * (s - 1) by ring]
  exact (norm_add_le_max _ _).trans (max_le_max (_root_.norm_pow_le _ _)
    ((norm_mul_le _ _).trans (mul_le_mul (norm_mul_le _ _) (tail hp hx)
      (norm_nonneg _) (by positivity))))

theorem triangle {E : Type*} [NormedAddCommGroup E] [IsUltrametricDist E]
    {x y z : E} {r : ℝ} (h : ‖x - y‖ ≤ r) (h' : ‖y - z‖ ≤ r) : ‖x - z‖ ≤ r := by
  rw [← sub_add_sub_cancel x y z]
  exact (norm_add_le_max _ _).trans (max_le h h')

variable [NormMulClass R] [CompleteSpace R]

/-- An actual compatible tower, close to 1 - a at every level, with a
uniformly better estimate at level zero. Here δ can be any upper bound
less than 1 on the norms of p and the second root a₂. -/
theorem tower (hp : p.Prime) (hp3 : 3 ≤ p) {a : ℕ → R}
    (ha : ∀ n, ‖a n‖ ≤ 1) (hpow : ∀ n, a (n + 1) ^ p = a n)
    {δ : ℝ} (hρ : ‖(p : R)‖ ≤ δ) (hδ : δ < 1) (ha₂ : ‖a 2‖ ≤ δ)
    (ha₁ : ‖a 1‖ ≤ ‖(p : R)‖) :
    ∃ q : ℕ → R, (∀ n, Tendsto (approx p (fun _ ↦ 1) a n) atTop (𝓝 (q n))) ∧
      (∀ n, q (n + 1) ^ p = q n) ∧ (∀ n, ‖q n‖ ≤ 1) ∧
      (∀ n, ‖q n - (1 - a n)‖ ≤ ‖(p : R)‖) ∧
      ‖q 0 - (1 - (p : R) * a 1)‖ ≤ ‖(p : R)‖ ^ 2 * δ := by
  have hs := hρ.trans_lt hδ
  obtain ⟨q, hlim, hq, hqn, herr, hclose⟩ := corrected_difference hp hs
    (x := fun _ ↦ 1) (y := a) (fun _ ↦ norm_one.le) ha (fun _ ↦ one_pow _) hpow
  refine ⟨q, hlim, hq, hqn, hclose, ?_⟩
  have ho := hp.odd_of_ne_two (by omega)
  have hfirst : ‖q 1 - (1 - a 1)‖ ≤ ‖(p : R)‖ * δ := by
    apply triangle (y := approx p (fun _ ↦ (1 : R)) a 1 1)
    · simpa [sq] using (herr 1 1).trans (by
        rw [show 1 + 1 = 2 by rfl, sq]
        exact mul_le_mul_of_nonneg_left hρ (norm_nonneg _))
    have H := binomial hp (x := (1 : R)) (y := -a 2) norm_one.le
      (by rw [norm_neg]; exact ha _)
    rw [one_pow, ho.neg_pow, hpow 1, norm_one, mul_one, norm_neg] at H
    simpa [approx, sub_eq_add_neg] using H.trans
      (mul_le_mul_of_nonneg_left ha₂ (norm_nonneg _))
  let x := q 1 - 1
  have hx' : ‖x - (-a 1)‖ ≤ ‖(p : R)‖ * δ := by
    rwa [show x - (-a 1) = q 1 - (1 - a 1) by dsimp [x]; ring]
  have hx : ‖x‖ ≤ ‖(p : R)‖ := by
    have H := triangle (z := (0 : R))
      (hx'.trans (mul_le_of_le_one_right (norm_nonneg _) hδ.le))
      (by rw [sub_zero, norm_neg]; exact ha₁)
    rwa [sub_zero] at H
  rw [← hq 0, show q (0 + 1) = 1 + x by dsimp [x]; ring]
  apply triangle (y := 1 + (p : R) * x)
  · apply (linearisation hp (hx.trans hs.le)).trans
    apply max_le
    · apply (pow_le_pow_left₀ (norm_nonneg _) hx _).trans
      apply (pow_le_pow_of_le_one (norm_nonneg _) hs.le hp3).trans
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_left hρ (sq_nonneg _)
    · rw [sq]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
        (hx.trans hρ) (norm_nonneg _) (by positivity)
  · rw [show 1 + (p : R) * x - (1 - (p : R) * a 1) = (p : R) * (x - (-a 1)) by ring,
      norm_mul, sq, mul_assoc]
    exact mul_le_mul_of_nonneg_left hx' (norm_nonneg _)

end ScottishBook.Question02.Carry
end
