module

public import LocalPerfectoid.Shared.SparseAnalytic

/-!
# Compatible powers for the sparse monomial construction

A sequence of compatible nonzero roots gives powers on all of ℤ[1/p].
For a perfect field the inverse iterates of Frobenius provide the roots.
-/

@[expose] public section

namespace LocalPerfectoid.Sparse

noncomputable section
open Classical

variable {p : ℕ} {F : Type*} [NontriviallyNormedField F] {a : ℚ}

theorem InGrid.degree (ha : InGrid p a) (h : 0 ≤ a) : Degree p a := by
  obtain ⟨k, n, hn⟩ := ha
  have hn' : 0 ≤ n := Int.cast_nonneg_iff (R := ℚ) |>.mp
    (hn ▸ mul_nonneg h (Nat.cast_nonneg (p ^ k)))
  exact ⟨k, n.toNat, by rw [hn, ← Int.cast_natCast, Int.toNat_of_nonneg hn']⟩

theorem InGrid.inv_pow (p : ℕ) [Fact p.Prime] (k : ℕ) :
    InGrid p ((p : ℚ) ^ k)⁻¹ := by
  have hp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  exact ⟨k, 1, by rw [Nat.cast_pow, inv_mul_cancel₀ (pow_ne_zero _ hp), Int.cast_one]⟩

namespace Powers

/-- Every value on the grid is a unit. -/
theorem ne_zero (P : Powers F p) (ha : InGrid p a) : P.val a ≠ 0 := by
  have h := P.add ha ha.neg
  rw [add_neg_cancel, P.zero] at h
  intro he
  rw [he, zero_mul] at h
  exact one_ne_zero h

theorem neg (P : Powers F p) (ha : InGrid p a) : P.val (-a) = (P.val a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← P.add ha.neg ha, neg_add_cancel, P.zero]

theorem val_natCast (P : Powers F p) (n : ℕ) : P.val n = P.val 1 ^ n := by
  simpa only [mul_one] using (P.pow (by simpa using InGrid.of_nat p 1 : InGrid p 1) n).2

theorem val_intCast (P : Powers F p) (n : ℤ) : P.val n = P.val 1 ^ n := by
  cases n with
  | ofNat m =>
    change P.val ((m : ℤ) : ℚ) = P.val 1 ^ (m : ℤ)
    rw [Int.cast_natCast, zpow_natCast, P.val_natCast]
  | negSucc m =>
    rw [Int.cast_negSucc, P.neg (InGrid.of_nat p _), P.val_natCast]
    rw [Int.negSucc_eq, ← Nat.cast_succ, zpow_neg, zpow_natCast]

theorem val_pow_eq (P : Powers F p) {k : ℕ} {n : ℤ} (hn : a * ↑(p ^ k : ℕ) = n) :
    P.val a ^ (p ^ k) = P.val 1 ^ n := by
  rw [← (P.pow (show InGrid p a from ⟨k, n, hn⟩) (p ^ k)).2,
    mul_comm, hn, P.val_intCast]

variable [Fact p.Prime]

theorem norm_eq_one (P : Powers F p) (hP : ‖P.val 1‖ = 1) (ha : InGrid p a) :
    ‖P.val a‖ = 1 := by
  obtain ⟨k, n, hn⟩ := ha
  apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero k (Fact.out : p.Prime).ne_zero)).mp
  rw [← norm_pow, P.val_pow_eq hn, norm_zpow, hP, one_zpow]

theorem norm_le_one (P : Powers F p) (hP : ‖P.val 1‖ ≤ 1) (ha : InGrid p a) (h : 0 ≤ a) :
    ‖P.val a‖ ≤ 1 := by
  obtain ⟨k, n, hn⟩ := ha.degree h
  apply (pow_le_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero k (Fact.out : p.Prime).ne_zero)).mp
  rw [← norm_pow, ← (P.pow ha _).2, mul_comm, hn, P.val_natCast, norm_pow]
  exact pow_le_one₀ (norm_nonneg _) hP

theorem val_div_pow (P : Powers F p) (a k : ℕ) :
    P.val ((a : ℚ) / (p : ℚ) ^ k) = P.val ((p : ℚ) ^ k)⁻¹ ^ a := by
  rw [div_eq_mul_inv, (P.pow (InGrid.inv_pow p k) a).2]

theorem root_step (P : Powers F p) (n : ℕ) :
    P.val ((p : ℚ) ^ (n + 1))⁻¹ ^ p = P.val ((p : ℚ) ^ n)⁻¹ := by
  have hp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [← (P.pow (InGrid.inv_pow p (n + 1)) p).2, pow_succ, mul_inv_rev, mul_inv_cancel_left₀ hp]

theorem root_pow_eq (P : Powers F p) (n : ℕ) :
    P.val ((p : ℚ) ^ n)⁻¹ ^ (p ^ n) = P.val 1 := by
  have hp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [← (P.pow (InGrid.inv_pow p n) (p ^ n)).2, Nat.cast_pow, mul_inv_cancel₀ (pow_ne_zero n hp)]

section Roots
variable (p : ℕ) [Fact p.Prime] (x : ℕ → F) (hx : x 0 ≠ 0)
    (h : ∀ n, x (n + 1) ^ p = x n)

omit [Fact p.Prime] in
include h in
private theorem roots_pow (k l : ℕ) : x (k+l) ^ (p^l) = x k := by
  induction l with
  | zero => simp
  | succ l ih => rw [Nat.add_succ, pow_succ', pow_mul, h, ih]

include hx h in
private theorem roots_ne (k : ℕ) : x k ≠ 0 := by
  intro he
  apply hx
  have e := roots_pow p x h 0 k
  rw [Nat.zero_add, he, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)] at e
  exact e.symm

def evalRoots (a : ℚ) : F :=
  if ha : InGrid p a then x ha.choose ^ ha.choose_spec.choose else 0

omit [Fact p.Prime] in
include h in
private theorem evalRoots_spec {k : ℕ} {n : ℤ} (hn : a * ↑(p ^ k : ℕ) = n) :
    evalRoots p x a = x k ^ n := by
  have ha : InGrid p a := ⟨k, n, hn⟩
  rw [evalRoots, dite_eq_left ha]
  let l := ha.choose
  let m := ha.choose_spec.choose
  have hm : a * ↑(p ^ l : ℕ) = m := ha.choose_spec.choose_spec
  have eq : ((p ^ k : ℕ) : ℤ) * m = ((p ^ l : ℕ) : ℤ) * n := by
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ← hm, ← hn]
    rw [mul_left_comm, mul_left_comm (↑(p ^ l : ℕ) : ℚ), mul_comm (↑(p ^ k : ℕ) : ℚ)]
  change x l ^ m = x k ^ n
  rw [← roots_pow p x h l k, ← roots_pow p x h k l, Nat.add_comm l k,
    ← zpow_natCast, ← zpow_mul, eq, zpow_mul, zpow_natCast]

/-- Compatible powers from a tower of roots in a possibly imperfect field. -/
def ofRoots : Powers F p where
  val := evalRoots p x
  zero := by
    rw [evalRoots_spec p x h (k := 0) (n := 0) (by simp), zpow_zero]
  add := by
    rintro a b ⟨k, m, hm⟩ ⟨l, n, hn⟩
    have hm' : a * ↑(p ^ (k+l) : ℕ) = ((m * (p ^ l : ℕ) : ℤ) : ℚ) := by
      rw [pow_add, Nat.cast_mul, ← mul_assoc, hm, Int.cast_mul, Int.cast_natCast]
    have hn' : b * ↑(p ^ (k+l) : ℕ) = ((n * (p ^ k : ℕ) : ℤ) : ℚ) := by
      rw [Nat.add_comm, pow_add, Nat.cast_mul, ← mul_assoc, hn, Int.cast_mul, Int.cast_natCast]
    have hs : (a + b) * ↑(p ^ (k+l) : ℕ) =
        ((m * (p ^ l : ℕ) + n * (p ^ k : ℕ) : ℤ) : ℚ) := by
      rw [add_mul, hm', hn', Int.cast_add]
    rw [evalRoots_spec p x h hs, evalRoots_spec p x h hm', evalRoots_spec p x h hn',
      zpow_add₀ (roots_ne p x hx h _)]

theorem ofRoots_val (a : ℤ) (k : ℕ) :
    (ofRoots p x hx h).val ((a : ℚ) / (p : ℚ)^k) = x k ^ a := by
  have hp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  exact evalRoots_spec p x h (by rw [Nat.cast_pow, div_mul_cancel₀ _ (pow_ne_zero k hp)])

theorem ofRoots_root (k : ℕ) :
    (ofRoots p x hx h).val ((p : ℚ)^k)⁻¹ = x k := by
  simpa only [Int.cast_one, one_div, zpow_one] using ofRoots_val p x hx h 1 k

theorem ofRoots_one : (ofRoots p x hx h).val 1 = x 0 := by
  simpa only [pow_zero, inv_one] using ofRoots_root p x hx h 0

end Roots

variable [CharP F p]

/-- Roots of a difference are the differences of the roots. -/
theorem root_sub (π P Q : Powers F p) (hQ : Q.val 1 = π.val 1 - P.val 1) (k : ℕ) :
    Q.val ((p : ℚ)^k)⁻¹ = π.val ((p : ℚ)^k)⁻¹ - P.val ((p : ℚ)^k)⁻¹ := by
  apply iterateFrobenius_inj F p k
  rw [iterateFrobenius_def, iterateFrobenius_def, sub_pow_char_pow,
    Q.root_pow_eq, P.root_pow_eq, π.root_pow_eq, hQ]

theorem val_sub_div_pow (π P Q : Powers F p) (hQ : Q.val 1 = π.val 1 - P.val 1)
    (a k : ℕ) : Q.val ((a : ℚ) / (p : ℚ)^k) =
      (π.val ((p : ℚ)^k)⁻¹ - P.val ((p : ℚ)^k)⁻¹) ^ a := by
  rw [Q.val_div_pow, root_sub π P Q hQ]

/-- In a perfect field, choose the unique roots by inverting Frobenius. -/
def ofPerfect (p : ℕ) [Fact p.Prime] [CharP F p] [PerfectRing F p]
    {x : F} (hx : x ≠ 0) : Powers F p :=
  ofRoots p (fun n => (iterateFrobeniusEquiv F p n).symm x)
    (by rw [iterateFrobeniusEquiv_zero]; exact hx) (by
      intro n
      rw [Nat.add_comm, iterateFrobeniusEquiv_symm_add_apply,
        iterateFrobeniusEquiv_one, frobeniusEquiv_symm_pow_p])

theorem ofPerfect_one (p : ℕ) [Fact p.Prime] [CharP F p] [PerfectRing F p]
    {x : F} (hx : x ≠ 0) : (ofPerfect p hx).val 1 = x := by
  rw [ofPerfect, ofRoots_one, iterateFrobeniusEquiv_zero]
  rfl

theorem ofPerfect_root (p : ℕ) [Fact p.Prime] [CharP F p] [PerfectRing F p]
    {x : F} (hx : x ≠ 0) (k : ℕ) :
    (ofPerfect p hx).val ((p : ℚ)^k)⁻¹ = (iterateFrobeniusEquiv F p k).symm x := by
  rw [ofPerfect, ofRoots_root]

end Powers

end
end LocalPerfectoid.Sparse
