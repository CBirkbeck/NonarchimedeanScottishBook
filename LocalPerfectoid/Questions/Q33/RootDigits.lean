module

public import LocalPerfectoid.Questions.Q33.RootNorm
public import Mathlib.Logic.Equiv.Fin.Basic

/-! # Collecting the p-th powers with common fractional exponent -/

@[expose] public section
noncomputable section
namespace ScottishThirtyThree.Roots

variable (p : ℕ)

/-- Split off the first base-p digit. -/
def group (n : ℕ) : Fin p × Fin (p ^ n) ≃ Fin (p ^ (n + 1)) :=
  finProdFinEquiv.trans (finCongr (pow_succ' p n).symm)

theorem group_val (n : ℕ) (i : Fin p) (j : Fin (p ^ n)) :
    (group p n (i, j)).val = j.val + p ^ n * i.val := rfl

variable [hp : Fact p.Prime]

theorem group_weight (n : ℕ) (i : Fin p) (j : Fin (p ^ n)) :
    (slot p (n + 1) (group p n (i, j))).val * p = (slot p n j).val + i.val := by
  have h : (p : ℝ) ≠ 0 := (Nat.cast_pos.mpr hp.out.pos).ne'
  have hn : ((p ^ n : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (pow_pos hp.out.pos _)).ne'
  rw [slot_val, slot_val, group_val, Nat.cast_add, Nat.cast_mul, pow_succ p n,
    Nat.cast_mul, div_mul_eq_div_div, div_mul_cancel₀ _ h, add_div, mul_div_cancel_left₀ _ hn]

variable (A : Type) [CommRing A]

def term (n : ℕ) (a : Fin (p ^ n) → A) (j : Fin (p ^ n)) := a j • u p A n ^ j.val

theorem sum_term (n : ℕ) (a : Fin (p ^ n) → A) :
    ∑ j, term p A n a j = incl p A n (∑ i, a i • basis p A n i) := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, incl_basis]; rfl

theorem expand_succ (x : D0 p A) : ∃ n a, (∑ j, term p A (n + 1) a j) = x := by
  obtain ⟨n, y, rfl⟩ := exists_stage p A x
  let z := trans p A n (n + 1) (Nat.le_succ n) y
  refine ⟨n, (basis p A (n + 1)).repr z, ?_⟩
  rw [sum_term, Module.Basis.sum_repr]
  exact incl_trans p A (Nat.le_succ n) y

omit hp in
theorem term_pow (n : ℕ) (a : Fin (p ^ (n + 1)) → A) (i : Fin p) (j : Fin (p ^ n)) :
    (term p A (n + 1) a (group p n (i, j))) ^ p =
      ((p : A) ^ i.val * (a (group p n (i, j))) ^ p) • u p A n ^ j.val := by
  rw [term, smul_pow, ← pow_mul, Nat.mul_comm, pow_mul, u_pow, group_val, pow_add (u p A n),
    pow_mul (u p A n), u_pow_level,
    mul_comm (u p A n ^ j.val), Algebra.smul_def, Algebra.smul_def, map_mul,
    map_pow (algebraMap A (D0 p A)) (p : A), map_natCast (algebraMap A (D0 p A)) p,
    ← mul_assoc, mul_comm (algebraMap A (D0 p A) _)]

def gathered (n : ℕ) (a : Fin (p ^ (n + 1)) → A) (j : Fin (p ^ n)) : A :=
  ∑ i : Fin p, (p : A) ^ i.val * (a (group p n (i, j))) ^ p

omit hp in
theorem sum_powers (n : ℕ) (a : Fin (p ^ (n + 1)) → A) :
    (∑ k, (term p A (n + 1) a k) ^ p) = ∑ j, term p A n (gathered p A n a) j := by
  rw [← (group p n).sum_comp (fun k ↦ (term p A (n + 1) a k) ^ p), Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl
  intro j _
  conv_rhs => rw [term, gathered, Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ ↦ term_pow p A n a i j

end ScottishThirtyThree.Roots
end
