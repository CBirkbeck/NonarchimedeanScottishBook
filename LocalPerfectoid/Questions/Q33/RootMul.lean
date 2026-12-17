module

public import LocalPerfectoid.Questions.Q33.RootBasis

/-! # The carry rule for multiplication in the root algebra -/

@[expose] public section
noncomputable section
namespace ScottishThirtyThree.Roots

variable {p : ℕ} [hp : Fact p.Prime]

/-- Integer part of a sum of two fractional exponents. -/
def carry (r s : Index p) : ℕ := if 1 ≤ r.val + s.val then 1 else 0

omit hp in
theorem carry_le (r s : Index p) : carry r s ≤ 1 := by
  unfold carry
  split <;> simp

theorem carry_slot (n : ℕ) (i j : Fin (p ^ n)) :
    carry (slot p n i) (slot p n j) = if p ^ n ≤ i.val + j.val then 1 else 0 := by
  have hd : (0 : ℝ) < ((p ^ n : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos hp.out.pos _)
  simp only [carry, slot_val, ← add_div, ← Nat.cast_add, le_div_iff₀ hd, one_mul, Nat.cast_le]

/-- A sum of two indices at the same stage discards at most one full turn. -/
theorem sum_slot (n : ℕ) (i j : Fin (p ^ n)) :
    ∃ k : Fin (p ^ n), i.val + j.val =
      k.val + p ^ n * carry (slot p n i) (slot p n j) := by
  rw [carry_slot]
  by_cases h : p ^ n ≤ i.val + j.val
  · refine ⟨⟨i.val + j.val - p ^ n, by omega⟩, ?_⟩
    rw [ite_eq_left h, mul_one]
    exact (Nat.sub_add_cancel h).symm
  · refine ⟨⟨i.val + j.val, lt_of_not_ge h⟩, ?_⟩
    rw [ite_eq_right h, mul_zero, add_zero]

theorem sum_val (n : ℕ) (i j k : Fin (p ^ n)) (c : ℕ)
    (h : i.val + j.val = k.val + p ^ n * c) :
    (slot p n k).val + c = (slot p n i).val + (slot p n j).val := by
  have hd : (0 : ℝ) < ((p ^ n : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos hp.out.pos _)
  rw [slot_val, slot_val, slot_val, ← add_div, ← Nat.cast_add, h, Nat.cast_add, Nat.cast_mul,
    add_div, mul_div_cancel_left₀ _ hd.ne']

/-- Fractional part of a sum of exponents. -/
def combine (r s : Index p) : Index p := by
  refine ⟨r.val + s.val - carry r s, ?_⟩
  obtain ⟨n, i, j, rfl, rfl⟩ := exists_common p r s
  obtain ⟨k, h⟩ := sum_slot n i j
  exact ⟨n, k, sub_eq_iff_eq_add.mpr (sum_val n i j k _ h).symm⟩

theorem combine_val (r s : Index p) :
    (combine r s).val + (carry r s : ℝ) = r.val + s.val :=
  sub_add_cancel _ _

theorem combine_slot (n : ℕ) (i j k : Fin (p ^ n))
    (h : i.val + j.val = k.val + p ^ n * carry (slot p n i) (slot p n j)) :
    combine (slot p n i) (slot p n j) = slot p n k :=
  Subtype.ext (add_right_cancel ((combine_val _ _).trans (sum_val n i j k _ h).symm))

variable (p) (A : Type) [CommRing A]

theorem powerBasis_mul (r s : Index p) :
    powerBasis p A r * powerBasis p A s =
      (p : A) ^ carry r s • powerBasis p A (combine r s) := by
  obtain ⟨n, i, j, rfl, rfl⟩ := exists_common p r s
  obtain ⟨k, h⟩ := sum_slot n i j
  rw [combine_slot n i j k h, powerBasis_slot, powerBasis_slot, powerBasis_slot,
    ← pow_add, h, pow_add, pow_mul, u_pow_level, Algebra.smul_def, map_pow, map_natCast
    (algebraMap A (D0 p A)) p, mul_comm]

end ScottishThirtyThree.Roots
end
