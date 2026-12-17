module
public import LocalPerfectoid.Questions.Q15.Digits

/-! # The normalized product of p-power factors -/

@[expose] public section
noncomputable section
namespace ScottishFifteen.Obstruction

open WittVector Finset

variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [CommRing V] [IsDomain V]
    [CharP V p] [PerfectRing V p] (D : Obstruction p V)
local notation "R" => WittVector p V
local notation "τ" => teichmuller p

def mass (n : ℕ) := ∏ i ∈ range n, D.a i ^ (p ^ (i + 1))

def weight (n : ℕ) := ∏ i ∈ range n, D.factor i ^ (p ^ (i + 1))

omit hp [IsDomain V] [CharP V p] [PerfectRing V p] in
theorem mass_dvd (n : ℕ) : D.mass n ∣ D.b := (D.weighted D.b).mpr dvd_rfl n

def tail (n : ℕ) := (D.mass_dvd n).choose

omit hp [IsDomain V] [CharP V p] [PerfectRing V p] in
theorem mass_tail (n : ℕ) : D.mass n * D.tail n = D.b := (D.mass_dvd n).choose_spec.symm

omit hp [CharP V p] [PerfectRing V p] in
theorem tail_succ (n : ℕ) : D.tail n = D.a n ^ (p ^ (n + 1)) * D.tail (n + 1) := by
  have hm : D.mass n ≠ 0 := fun h ↦ D.b_ne (by rw [← D.mass_tail n, h, zero_mul])
  apply mul_left_cancel₀ hm
  rw [D.mass_tail, ← mul_assoc, ← D.mass_tail (n + 1), mass, mass, prod_range_succ]

def partialProduct (n : ℕ) : R := τ (D.tail n) * D.weight n

omit [IsDomain V] [PerfectRing V p] in
theorem weight_reduce (n : ℕ) : constantCoeff (D.weight n) = D.mass n := by
  simp only [weight, mass, map_prod, map_pow, factor_reduce]

omit [IsDomain V] [PerfectRing V p] in
theorem partial_reduce (n : ℕ) : constantCoeff (D.partialProduct n) = D.b := by
  rw [partialProduct, map_mul, weight_reduce, mul_comm]
  exact D.mass_tail n

omit [PerfectRing V p] [CharP V p] in
theorem product_step (n : ℕ) :
    (p : R) ^ n ∣ D.partialProduct (n + 1) - D.partialProduct n := by
  have h : (p : R) ∣ D.factor n - τ (D.a n) := by
    rw [factor, sub_right_comm, sub_self, zero_sub]
    exact dvd_neg.mpr dvd_rfl
  have h' := (pow_dvd_pow (p : R) (show n ≤ n + 1 + 1 by omega)).trans (deepen h (n + 1))
  rw [partialProduct, partialProduct, D.tail_succ n, weight, weight, prod_range_succ, map_mul,
    map_pow]
  convert dvd_mul_of_dvd_left h' (τ (D.tail (n + 1)) * D.weight n) using 1
  unfold weight
  ring

/-- Construct the first witness and retain divisibility by each finite prefix. -/
theorem first :
    ∃ f : R, constantCoeff f = D.b ∧ (∀ n, (p : R) ^ n ∣ f - D.partialProduct n) ∧
      ∀ n, D.weight n ∣ f := by
  obtain ⟨f, hf⟩ := adic_limit (p : R) D.partialProduct D.product_step
  refine ⟨f, ?_, hf, fun n ↦ ?_⟩
  · have h := hf 1
    rwa [pow_one, p_dvd_iff, map_sub, D.partial_reduce, sub_eq_zero] at h
  have hn : constantCoeff (D.weight n) ≠ 0 := by
    rw [D.weight_reduce]
    exact fun h ↦ D.b_ne (by rw [← D.mass_tail n, h, zero_mul])
  apply closed_dvd (p : R) witt_p_ne (regular_p hn)
  intro m
  have hd : D.weight n ∣ D.partialProduct (n + m) :=
    dvd_mul_of_dvd_right (prod_dvd_prod_of_subset _ _ _
      (range_mono (Nat.le_add_right n m))) _
  obtain ⟨z, hz⟩ := hd
  refine ⟨z, ?_⟩
  rw [← hz]
  exact (pow_dvd_pow _ (Nat.le_add_left m n)).trans (hf _)

end ScottishFifteen.Obstruction
end
