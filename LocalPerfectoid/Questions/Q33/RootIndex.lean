module

public import LocalPerfectoid.Questions.Q33.RootsCoeff
public import Mathlib.Basic.Real.Basic

/-! # Fractional exponents for the tower of roots -/

@[expose] public section
noncomputable section
namespace ScottishThirtyThree.Roots

variable (p : ℕ)

/-- Nonnegative fractions strictly less than one with p-power denominator. -/
abbrev Index := {r : ℝ // ∃ n : ℕ, ∃ i : Fin (p ^ n), r = i.val / ((p ^ n : ℕ) : ℝ)}

instance : Zero (Index p) :=
  ⟨⟨0, 0, ⟨0, by rw [pow_zero]; exact Nat.one_pos⟩, by simp⟩⟩

theorem zero_val : (0 : Index p).val = 0 := rfl

variable [hp : Fact p.Prime]

/-- Embed the basis at level n by assigning each root power its exponent. -/
def slot (n : ℕ) : Fin (p ^ n) ↪ Index p where
  toFun i := ⟨i.val / ((p ^ n : ℕ) : ℝ), n, i, rfl⟩
  inj' i j h := by
    have hd : (0 : ℝ) < ((p ^ n : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos hp.out.pos _)
    exact Fin.ext (Nat.cast_injective (R := ℝ) ((div_left_inj₀ hd.ne').mp
      (congrArg Subtype.val h)))

theorem slot_val (n : ℕ) (i : Fin (p ^ n)) :
    (slot p n i).val = i.val / ((p ^ n : ℕ) : ℝ) := rfl

theorem slot_zero (n : ℕ) : slot p n 0 = 0 := by
  apply Subtype.ext
  rw [slot_val, Fin.val_zero, Nat.cast_zero, zero_div, zero_val]

theorem exists_slot (r : Index p) : ∃ n i, slot p n i = r := by
  obtain ⟨n, i, h⟩ := r.property
  exact ⟨n, i, Subtype.ext h.symm⟩

include hp in
theorem bounds (r : Index p) : 0 ≤ r.val ∧ r.val < 1 := by
  obtain ⟨n, i, rfl⟩ := exists_slot p r
  have hd : (0 : ℝ) < ((p ^ n : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos hp.out.pos _)
  rw [slot_val]
  exact ⟨div_nonneg (Nat.cast_nonneg _) hd.le, (div_lt_one hd).mpr (Nat.cast_lt.mpr i.isLt)⟩

theorem slot_shift {n m : ℕ} (h : n ≤ m) (i : Fin (p ^ n)) :
    slot p m (shift p h i) = slot p n i := by
  apply Subtype.ext
  rw [slot_val, slot_val]
  change ((p ^ (m - n) * i.val : ℕ) : ℝ) / ((p ^ m : ℕ) : ℝ) = _
  rw [← Nat.pow_sub_mul_pow p h, Nat.cast_mul, Nat.cast_mul]
  exact mul_div_mul_left _ _ (Nat.cast_pos.mpr (pow_pos hp.out.pos _)).ne'

theorem exists_common (r s : Index p) :
    ∃ n i j, slot p n i = r ∧ slot p n j = s := by
  obtain ⟨k, i, rfl⟩ := exists_slot p r
  obtain ⟨l, j, rfl⟩ := exists_slot p s
  exact ⟨max k l, _, _, slot_shift p (le_max_left k l) i, slot_shift p (le_max_right k l) j⟩

end ScottishThirtyThree.Roots
end
