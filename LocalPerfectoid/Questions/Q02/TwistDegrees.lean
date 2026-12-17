module

public import LocalPerfectoid.Questions.Q02.Triangular
public import LocalPerfectoid.Questions.Q02.GaussObstruction
import Mathlib.Tactic.Linarith

/-!
# The degree tests for the actual corrected towers

Measure the exponent in units of the n-th root of the latest original
variable. We need only multiplication, negation, and vanishing of the
chosen projection in nonzero degree. No expansion of a corrected tower
as an infinite sum of homogeneous elements is required.
-/

@[expose] public section
namespace ScottishBook.Question02.Carry

variable {D F : Type*} [NormedCommRing D] [NormedAddCommGroup F] {p : ℕ}
  {P : D →+ F} {r : ℝ}

/-- A partial grading suffices. The relation may omit inhomogeneous
elements and elements of fractional degree at the chosen root level. -/
structure Weight (P : D →+ F) where
  hom : ℤ → D → Prop
  one : hom 0 1
  neg : ∀ {m x}, hom m x → hom m (-x)
  mul : ∀ {m n x y}, hom m x → hom n y → hom (m + n) (x * y)
  vanish : ∀ {m x}, hom m x → m ≠ 0 → P x = 0

theorem Weight.pow (G : Weight P) {k : ℤ} {x : D} (hx : G.hom k x) (m : ℕ) :
    G.hom (k * m) (x ^ m) := by
  induction m with
  | zero => simpa using G.one
  | succ m ih =>
    rw [pow_succ, Nat.cast_succ, mul_add, mul_one]
    exact G.mul ih hx

namespace Twist
variable [NormOneClass D] [NormMulClass D] (T : Twist p D)

private theorem term (hp : 0 < p) (n : ℕ) (G : Weight P)
    (hu : G.hom (-1) (↑(T.w n)⁻¹ : D)) (hb : G.hom 0 (T.b n)) :
    ∃ y : D, G.hom (1 - p) y ∧ ‖y‖ < 1 ∧
      ‖(T.W n : D) - ((T.w n : D) + y)‖ ≤ ‖(p : D)‖ := by
  let a := T.b n * (↑(T.w n)⁻¹ : D) ^ (p - 1)
  refine ⟨-a, ?_, ?_, ?_⟩
  · have h := G.neg (G.mul hb (G.pow hu (p - 1)))
    rwa [show (0 : ℤ) + -1 * ↑(p - 1 : ℕ) = 1 - p by omega] at h
  · dsimp only [a]
    rw [norm_neg, norm_mul, norm_pow, unit_inv_norm (T.wn n), one_pow, mul_one]
    exact T.bn n
  · rw [show (T.W n : D) - ((T.w n : D) + -a) = (T.W n : D) + a - T.w n by ring]
    exact T.forward_error hp n

theorem positive (hp : 0 < p) (n m : ℕ) (hm : 0 < m) (G : Weight P)
    (hw : G.hom 1 (T.w n : D)) (hu : G.hom (-1) (↑(T.w n)⁻¹ : D))
    (hb : G.hom 0 (T.b n)) {A : D} (ha : G.hom 0 A) (hA : ‖A‖ ≤ 1) :
    DegreeTest p P r (A * (T.W n : D) ^ m) := by
  obtain ⟨y, hy, hyn, he⟩ := T.term hp n G hu hb
  refine .positive A _ _ y m hA (T.Wn n).le (T.wn n).le hyn.le he hm ?_
  intro j hj hne
  apply G.vanish (G.mul ha (G.mul (G.pow hy j) (G.pow hw (m - j))))
  rw [Nat.cast_sub hj]
  have hne' : (m : ℤ) ≠ (p : ℤ) * j := by exact_mod_cast hne
  intro h
  exact hne' (by linarith)

theorem negative (hp : 0 < p) (n m : ℕ) (G : Weight P)
    (hu : G.hom (-1) (↑(T.w n)⁻¹ : D)) (hb : G.hom 0 (T.b n))
    {A : D} (ha : G.hom 0 A) (hA : ‖A‖ ≤ 1) :
    DegreeTest p P r (A * (↑(T.W n)⁻¹ : D) ^ (m + 1)) := by
  obtain ⟨y, hy, hyn, he⟩ := T.term hp n G hu hb
  refine .negative A _ _ _ _ y m hA (unit_inv_norm (T.Wn n)).le
    (unit_inv_norm (T.wn n)).le hyn (T.W n).mul_inv (T.w n).mul_inv he ?_
  intro k j hk
  apply G.vanish (G.mul (G.mul ha (G.pow hu k)) (G.pow hy j))
  have h₁ : (0 : ℤ) < k := by exact_mod_cast hk
  have h₂ : (1 : ℤ) - p ≤ 0 := by omega
  exact ne_of_lt (by linarith [mul_nonpos_of_nonpos_of_nonneg h₂ (Int.natCast_nonneg j)])

end Twist
end ScottishBook.Question02.Carry
end
