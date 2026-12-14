module
public import LocalPerfectoid.Questions.Q05.FiveNegativeWitt
public import LocalPerfectoid.Shared.TameModel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace ScottishFive
open Polynomial
noncomputable section

/-- Successive iterates of X ↦ X² - X + 1 are pairwise comaximal,
even before reduction, since the orbit of zero is 0,1,1,… . -/
def iterPoly : ℕ → ℤ[X]
  | 0 => X
  | i+1 => iterPoly i ^ 2 - iterPoly i + 1

theorem iterPoly_ne_zero (i : ℕ) : iterPoly i ≠ 0 := by
  have he : eval (1:ℤ) (iterPoly i) = 1 := by
    induction i with
    | zero => simp [iterPoly]
    | succ i ih => simp [iterPoly, ih]
  intro h
  rw [h, eval_zero] at he
  exact zero_ne_one he

private lemma iterPoly_dvd (i k : ℕ) :
    iterPoly i ∣ iterPoly (i+k+1) - 1 := by
  induction k with
  | zero =>
    refine ⟨iterPoly i - 1, ?_⟩
    rw [Nat.add_zero, iterPoly]
    ring
  | succ k ih =>
    rw [← Nat.add_assoc i, iterPoly, add_sub_cancel_right]
    exact dvd_trans ih ⟨iterPoly (i+k+1), by ring⟩

private lemma iterPoly_lt {i j : ℕ} (h : i < j) : IsCoprime (iterPoly i) (iterPoly j) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
  obtain ⟨c, hc⟩ := iterPoly_dvd i k
  exact ⟨-c, 1, by linear_combination hc⟩

theorem iterPoly_coprime : Pairwise (fun i j => IsCoprime (iterPoly i) (iterPoly j)) := by
  intro i j hij
  exact (lt_or_gt_of_ne hij).elim iterPoly_lt fun h => (iterPoly_lt h).symm

/-- Exponents can grow independently of the comaximality argument. -/
theorem iterPoly_power_coprime (p : ℕ) :
    Pairwise (fun i j => IsCoprime
      (Ideal.Quotient.mk (Ideal.span {(p : ℤ[X])}) (iterPoly i ^ (i+1)))
      (Ideal.Quotient.mk (Ideal.span {(p : ℤ[X])}) (iterPoly j ^ (j+1)))) :=
  fun _ _ hij => (iterPoly_coprime hij).pow.map _

variable (K : Type*) [NormedField K] [IsUltrametricDist K]

/-- The closed unit ball of the chosen nonarchimedean field. -/
def coeffPlus : Subring K where
  carrier := {x | ‖x‖ ≤ 1}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := fun {x y} hx hy => (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
  neg_mem' := by intro x hx; simpa using hx
  mul_mem' := fun {x y} hx hy => by
    change ‖x*y‖ ≤ 1
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg y) hx).trans hy

variable [IsAlgClosed K]

instance coeffPlus_perfect (p : ℕ) [Fact p.Prime] [CharP K p] :
    PerfectRing (coeffPlus K) p := by
  have : CharP (coeffPlus K) p :=
    ((coeffPlus K).subtype.charP_iff Subtype.val_injective p).mpr inferInstance
  refine PerfectRing.ofSurjective _ _ fun x => ?_
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (x:K) (Fact.out : p.Prime).pos
  have hm : ‖z‖ ≤ 1 := by
    rw [← pow_le_one_iff_of_nonneg (norm_nonneg _) (Fact.out : p.Prime).ne_zero, ← norm_pow, hz]
    exact x.property
  exact ⟨⟨z,hm⟩, Subtype.ext hz⟩

private lemma iterPoly_preimage (y : coeffPlus K) :
    ∃ x : coeffPlus K, x^2 - x + 1 = y := by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root ((X:K[X]) ^ 2 - X + 1 - C (y:K))
    (show _ ≠ ((0:ℕ):WithBot ℕ) from degree_ne_of_natDegree_ne (by
      rw [natDegree_sub_C, natDegree_add_one, natDegree_X_pow_sub_X (by decide : 1 < 2)]
      decide))
  rw [IsRoot.def, eval_sub, eval_add, eval_sub, eval_pow, eval_X, eval_one, eval_C,
    sub_eq_zero] at hx
  have hm : ‖x‖ ≤ 1 := by
    by_contra! h
    have he : x^2 = x + ((y:K) + -1) := by rw [← hx]; ring
    have hy : ‖(y:K) + -1‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le y.property (by simp))
    apply (lt_self_pow₀ h (by decide : 1 < 2)).not_ge
    rw [← norm_pow, he]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le le_rfl (hy.trans h.le))
  exact ⟨⟨x,hm⟩, Subtype.ext hx⟩

theorem iterPoly_surjective (i : ℕ) : Function.Surjective
    (fun x : coeffPlus K => aeval x (iterPoly i)) := by
  induction i with
  | zero => intro y; exact ⟨y, by simp [iterPoly]⟩
  | succ i ih =>
    intro y
    obtain ⟨x,hx⟩ := iterPoly_preimage K y
    obtain ⟨z,hz⟩ := ih x
    refine ⟨z, ?_⟩
    change aeval z (iterPoly i) = x at hz
    simp [iterPoly, hz, hx]

/-- For every algebraically closed nonarchimedean field of characteristic p,
the displayed numerator over the Witt ring of the product of unit balls
forces failure of a common denominator. -/
theorem iterPoly_bad_chart (p : ℕ) [Fact p.Prime] [CharP K p] :
    ∃ t : ℕ → coeffPlus K,
      ¬Controlled p (negativeChart iterPoly p (WittVector.teichmuller p t)) := by
  have : CharP (coeffPlus K) p :=
    ((coeffPlus K).subtype.charP_iff Subtype.val_injective p).mpr inferInstance
  choose t ht using fun i => iterPoly_surjective K i 0
  exact ⟨t, five_negative_witt iterPoly iterPoly_ne_zero t ht⟩

open scoped ScottishBookTame.Model in
/-- Specialize to the completed algebraic closure of the Laurent series field. -/
theorem explicit_bad_chart (p : ℕ) [Fact p.Prime] :
    ∃ t : ℕ → coeffPlus (ScottishBookTame.Model.K p),
      ¬Controlled p (negativeChart iterPoly p (WittVector.teichmuller p t)) :=
  iterPoly_bad_chart _ p

end
end ScottishFive
