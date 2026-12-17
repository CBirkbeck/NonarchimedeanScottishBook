module

public import LocalPerfectoid.Questions.Q02.MonomialTowers
public import LocalPerfectoid.Questions.Q02.TriangularCriterion
public import LocalPerfectoid.Shared.GridPower

/-!
# Grid powers of unit towers

The coordinate changes are units of a ring, so the group version of the
grid power calculation is useful. The proof of independence of denominator
follows Shared.GridPower. We also record the bound for finite products of
units congruent to one in the residue ring.
-/

@[expose] public section
noncomputable section
namespace ScottishBook.Question02.Toric
open LocalPerfectoid.Sparse Carry IsUltrametricDist

variable {p : ℕ} {G : Type*} [CommGroup G]

structure Chain (p : ℕ) (G : Type*) [CommGroup G] where
  x : ℕ → G
  pow : ∀ i, x (i + 1) ^ p = x i

namespace Chain
variable (c : Chain p G)

theorem iterate (k l : ℕ) : c.x (k + l) ^ (p ^ l) = c.x k := by
  induction l with
  | zero => simp
  | succ l ih => rw [Nat.add_succ, pow_succ', pow_mul, c.pow, ih]

open scoped Classical in
def atGrid (a : ℚ) : G :=
  if h : InGrid p a then c.x h.choose ^ h.choose_spec.choose else 1

theorem spec {a : ℚ} {k : ℕ} {n : ℤ} (hn : a * ↑(p ^ k : ℕ) = n) :
    c.atGrid a = c.x k ^ n := by
  have ha : InGrid p a := ⟨k, n, hn⟩
  rw [atGrid, dite_eq_left ha]
  let l := ha.choose
  let m := ha.choose_spec.choose
  have hm : a * ↑(p ^ l : ℕ) = m := ha.choose_spec.choose_spec
  have eq : ((p ^ k : ℕ) : ℤ) * m = ((p ^ l : ℕ) : ℤ) * n := by
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ← hm, ← hn]
    rw [mul_left_comm, mul_left_comm (↑(p ^ l : ℕ) : ℚ), mul_comm (↑(p ^ k : ℕ) : ℚ)]
  change c.x l ^ m = c.x k ^ n
  rw [← c.iterate l k, ← c.iterate k l, Nat.add_comm l k,
    ← zpow_natCast, ← zpow_mul, eq, zpow_mul, zpow_natCast]

@[simp] theorem zero : c.atGrid 0 = 1 := by
  rw [c.spec (k := 0) (n := 0) (by simp), zpow_zero]

theorem add {a b : ℚ} (ha : InGrid p a) (hb : InGrid p b) :
    c.atGrid (a + b) = c.atGrid a * c.atGrid b := by
  obtain ⟨k, m, hm⟩ := ha
  obtain ⟨l, n, hn⟩ := hb
  have hm' : a * ↑(p ^ (k + l) : ℕ) = ((m * (p ^ l : ℕ) : ℤ) : ℚ) := by
    rw [pow_add, Nat.cast_mul, ← mul_assoc, hm, Int.cast_mul, Int.cast_natCast]
  have hn' : b * ↑(p ^ (k + l) : ℕ) = ((n * (p ^ k : ℕ) : ℤ) : ℚ) := by
    rw [Nat.add_comm, pow_add, Nat.cast_mul, ← mul_assoc, hn, Int.cast_mul, Int.cast_natCast]
  have hs : (a + b) * ↑(p ^ (k + l) : ℕ) =
      ((m * (p ^ l : ℕ) + n * (p ^ k : ℕ) : ℤ) : ℚ) := by
    rw [add_mul, hm', hn', Int.cast_add]
  rw [c.spec hs, c.spec hm', c.spec hn', zpow_add]

theorem neg {a : ℚ} (ha : InGrid p a) : c.atGrid (-a) = (c.atGrid a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← c.add ha.neg ha, neg_add_cancel, c.zero]

theorem root [Fact p.Prime] (n : ℕ) : c.atGrid ((p : ℚ) ^ n)⁻¹ = c.x n := by
  have hp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [c.spec (k := n) (n := 1) (by rw [Nat.cast_pow, inv_mul_cancel₀ (pow_ne_zero n hp),
      Int.cast_one]), zpow_one]

end Chain

variable {R : Type*} [NormedCommRing R] [NormMulClass R] [NormOneClass R]
  [IsUltrametricDist R]

def Near (x : Rˣ) : Prop := ‖(x : R) - 1‖ < 1

omit [NormOneClass R] [NormMulClass R] in
theorem equal_norm {x y : R} (h : ‖x - y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  apply le_antisymm
  · have he := norm_add_le_max (x - y) y
    rw [sub_add_cancel, max_eq_right h.le] at he
    exact he
  · have he := norm_add_le_max (y - x) x
    rw [sub_add_cancel, norm_sub_rev] at he
    exact (le_max_iff.mp he).resolve_left h.not_ge

namespace Near

omit [NormMulClass R] [IsUltrametricDist R] [NormOneClass R] in
theorem one : Near (1 : Rˣ) := by simp [Near]

omit [NormMulClass R] in
theorem norm {u : Rˣ} (h : Near u) : ‖(u : R)‖ = 1 := by
  have he : ‖(u : R) - 1‖ < ‖(1 : R)‖ := by rw [norm_one]; exact h
  exact (equal_norm he).trans norm_one

theorem mul {u v : Rˣ} (hu : Near u) (hv : Near v) : Near (u * v) := by
  unfold Near
  rw [Units.val_mul, show (u : R) * v - 1 = u * ((v : R) - 1) + ((u : R) - 1) by ring]
  apply (norm_add_le_max _ _).trans_lt
  rw [norm_mul, hu.norm, one_mul]
  exact max_lt hv hu

theorem inv {u : Rˣ} (hu : Near u) : Near u⁻¹ := by
  unfold Near
  rw [show (↑u⁻¹ : R) - 1 = (↑u⁻¹ : R) * (1 - u) by rw [mul_sub, mul_one, Units.inv_mul],
    norm_mul, unit_inv_norm hu.norm, one_mul, norm_sub_rev]
  exact hu

theorem pow {u : Rˣ} (h : Near u) (n : ℕ) : Near (u ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem zpow {u : Rˣ} (h : Near u) (n : ℤ) : Near (u ^ n) := by
  cases n with
  | ofNat n => simpa using h.pow n
  | negSucc n => rw [zpow_negSucc]; exact (h.pow _).inv

theorem prod {ι : Type*} {s : Finset ι} {f : ι → Rˣ} (h : ∀ i ∈ s, Near (f i)) :
    Near (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).mul (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

end Near
end ScottishBook.Question02.Toric
end
end
