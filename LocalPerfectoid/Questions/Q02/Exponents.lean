module

public import LocalPerfectoid.Shared.ExtendedPerfect
public import Mathlib.Data.Finsupp.Encodable
public import LocalPerfectoid.Shared.SparseGauss

/-!
# The concrete exponent monoids and fresh torus variables

Use a single countable stock of variables. Pair a code of the entire
monomial with a strict upper bound on its variable indices. Unassigned
variables may be kept fixed by the coordinate change.
-/

@[expose] public section
noncomputable section
namespace ScottishBook.Question02.Toric
open LocalPerfectoid.Sparse

abbrev M := ℚ × ℚ × (ℕ →₀ ℚ)
variable {p : ℕ}

def U : M := (1, 0, 0)
def V : M := (0, 1, 0)
def W (i : ℕ) : M := (0, 0, Finsupp.single i 1)

theorem grid_zero (p : ℕ) : InGrid p 0 := by simpa using InGrid.of_nat p 0
theorem grid_one (p : ℕ) : InGrid p 1 := by simpa using InGrid.of_nat p 1

def circle (p : ℕ) : AddSubmonoid M where
  carrier := {x | InGrid p x.1 ∧ InGrid p x.2.1 ∧ 0 ≤ x.2.1 ∧ ∀ i, InGrid p (x.2.2 i)}
  zero_mem' := ⟨grid_zero p, grid_zero p, le_rfl, fun _ ↦ grid_zero p⟩
  add_mem' := by
    rintro x y ⟨hx, hx', ha, h⟩ ⟨hy, hy', hb, h'⟩
    exact ⟨hx.add hy, hx'.add hy', add_nonneg ha hb, fun i ↦ (h i).add (h' i)⟩

def disc (p : ℕ) : AddSubmonoid M where
  carrier := {x | x ∈ circle p ∧ 0 ≤ x.1}
  zero_mem' := ⟨(circle p).zero_mem, le_rfl⟩
  add_mem' := fun ha hb ↦ ⟨(circle p).add_mem ha.1 hb.1, add_nonneg ha.2 hb.2⟩

theorem disc_le_circle (p : ℕ) : disc p ≤ circle p := fun _ h ↦ h.1

theorem U_mem (p : ℕ) : U ∈ disc p :=
  ⟨⟨grid_one p, grid_zero p, le_rfl, fun _ ↦ grid_zero p⟩, zero_le_one⟩

theorem V_mem (p : ℕ) : V ∈ disc p :=
  ⟨⟨grid_zero p, grid_one p, zero_le_one, fun _ ↦ grid_zero p⟩, le_rfl⟩

theorem W_mem (p i : ℕ) : W i ∈ disc p := by
  refine ⟨⟨grid_zero p, grid_zero p, le_rfl, fun k ↦ ?_⟩, le_rfl⟩
  by_cases h : i = k
  · simpa [W, h] using grid_one p
  · simpa [W, Finsupp.single_eq_of_ne (Ne.symm h)] using grid_zero p

/-- Clearing negative u-exponents uses integral, nonnegative powers. -/
theorem clear {x : M} (h : x ∈ circle p) : ∃ n : ℕ, x + n • U ∈ disc p := by
  obtain ⟨n, hn⟩ := exists_nat_gt (-x.1)
  refine ⟨n, (circle p).add_mem h ((circle p).nsmul_mem (disc_le_circle p (U_mem p)) n), ?_⟩
  simp only [U, Prod.fst_add, Prod.smul_fst, nsmul_eq_mul, mul_one]
  rw [add_comm]
  exact neg_le_iff_add_nonneg.mp hn.le

def root (p : ℕ) (x : M) : M := (x.1 / p, x.2.1 / p, (p : ℚ)⁻¹ • x.2.2)

variable [Fact p.Prime]

theorem root_pow (p : ℕ) [Fact p.Prime] (x : M) : p • root p x = x := by
  have hp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [root, nsmul_eq_mul, div_eq_inv_mul, hp]
  · simp [root, nsmul_eq_mul, div_eq_inv_mul, hp]
  · ext i
    simp [root, Finsupp.smul_apply, nsmul_eq_mul, smul_eq_mul, hp]

theorem root_circle {x : M} (h : x ∈ circle p) : root p x ∈ circle p := by
  refine ⟨h.1.divide, h.2.1.divide, div_nonneg h.2.2.1 (by positivity), fun i ↦ ?_⟩
  simpa [root, Finsupp.smul_apply, smul_eq_mul, div_eq_inv_mul] using (h.2.2.2 i).divide

theorem root_disc {x : M} (h : x ∈ disc p) : root p x ∈ disc p :=
  ⟨root_circle h.1, div_nonneg h.2 (by positivity)⟩

omit [Fact p.Prime] in
theorem root_support (x : M) : (root p x).2.2.support ⊆ x.2.2.support :=
  Finsupp.support_smul

/-- Index the new coordinate for a monomial by a natural number strictly
greater than each index in its support. -/
def fresh : M ↪ ℕ :=
  let code := (Countable.exists_injective_nat M).choose
  ⟨fun x ↦ Nat.pair (x.2.2.support.sup id + 1) (code x),
    fun _ _ h ↦ (Countable.exists_injective_nat M).choose_spec (Nat.pair_eq_pair.mp h).2⟩

theorem before_fresh {x : M} {i : ℕ} (hi : i ∈ x.2.2.support) : i < fresh x :=
  (Nat.succ_le_succ (Finset.le_sup (f := id) hi)).trans (Nat.left_le_pair _ _)

theorem fresh_zero (x : M) : x.2.2 (fresh x) = 0 := by
  by_contra h
  exact lt_irrefl _ (before_fresh (Finsupp.mem_support_iff.mpr h))

end ScottishBook.Question02.Toric
end
end
