module

public import LocalPerfectoid.Questions.Q15.Product

/-! # A second Witt witness with exact multiplicity one -/

@[expose] public section
noncomputable section
namespace ScottishFifteen.Obstruction
open WittVector Finset

variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [CommRing V] [IsDomain V]
    [CharP V p] [PerfectRing V p] (D : Obstruction p V)
local notation "R" => WittVector p V

omit [PerfectRing V p] in
private lemma off_diagonal (f : R) (hf : ∀ n, D.weight n ∣ f) (F : ℕ → R)
    (hF : ∀ i, f = D.factor i ^ (p ^ (i + 1)) * F i)
    (i j : ℕ) (hij : i ≠ j) : D.factor i ^ 2 ∣ F j := by
  have hs : ({j, i} : Finset ℕ) ⊆ range (i + j + 1) := by
    intro a ha
    simp only [mem_insert, mem_singleton] at ha
    exact mem_range.mpr (by omega)
  have hd := (prod_dvd_prod_of_subset _ _ (fun k ↦ D.factor k ^ (p ^ (k + 1))) hs).trans
    (hf (i + j + 1))
  rw [prod_insert (by simpa using Ne.symm hij : j ∉ ({i} : Finset ℕ)),
    prod_singleton, hF j, mul_dvd_mul_iff_left (pow_ne_zero _ (D.factor_ne j))] at hd
  exact (pow_dvd_pow _ (hp.out.two_le.trans (Nat.le_self_pow (by omega) p))).trans hd

/-- The i-th summand determines the residue of the sum modulo the square
of the i-th factor because all other summands vanish there. -/
theorem second (f : R) (hf : ∀ n, D.weight n ∣ f) (F : ℕ → R)
    (hF : ∀ i, f = D.factor i ^ (p ^ (i + 1)) * F i)
    (hr : ∀ i, Regular (D.factor i) (F i)) :
    ∃ g : R, (∀ i, ∃ z : R, g = D.factor i * z ∧ Regular (D.factor i) z) ∧
      ∀ i j, i ≠ j → Regular (D.factor i) (D.factor j) := by
  have hoff := D.off_diagonal f hf F hF
  let term (i : ℕ) := D.factor i * ((p : R) ^ i * F i)
  obtain ⟨g, hg⟩ := adic_limit (p : R) (fun n ↦ ∑ i ∈ range n, term i) (fun n ↦ by
    rw [sum_range_succ, add_sub_cancel_left]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  refine ⟨g, fun i ↦ ?_, fun i j hij ↦ (hr i).of_dvd ?_⟩
  · have hn : constantCoeff (D.factor i) ≠ 0 := by rw [D.factor_reduce]; exact D.a_ne i
    have hd : D.factor i ^ 2 ∣ g - term i := by
      apply closed_dvd (p : R) witt_p_ne ((regular_p hn).pow_right 2)
      intro n
      let s := range (i + n + 1)
      have hi : i ∈ s := mem_range.mpr (by omega)
      have ht : D.factor i ^ 2 ∣ ∑ j ∈ s.erase i, term j := by
        apply Finset.dvd_sum
        intro j hj
        exact dvd_mul_of_dvd_right
          (dvd_mul_of_dvd_right (hoff i j (Ne.symm (mem_erase.mp hj).1)) _) _
      obtain ⟨a, ha⟩ := ht
      refine ⟨a, ?_⟩
      rw [← ha, sub_sub, add_comm, Finset.sum_erase_add _ _ hi]
      exact (pow_dvd_pow _ (show n ≤ i + n + 1 by omega)).trans (hg _)
    obtain ⟨y, hy⟩ := hd
    refine ⟨(p : R) ^ i * F i + D.factor i * y, ?_, ?_⟩
    · rw [mul_add, ← mul_assoc (D.factor i) (D.factor i), ← sq, ← hy]
      exact (add_sub_cancel _ _).symm
    · intro z hz
      apply (((p_regular hn).pow_right i).mul (hr i)) z
      rw [add_mul, mul_assoc (D.factor i)] at hz
      simpa only [add_sub_cancel_right] using dvd_sub hz (dvd_mul_right (D.factor i) (y * z))
  · exact (dvd_pow_self _ (by decide : 2 ≠ 0)).trans (hoff j i hij.symm)

end ScottishFifteen.Obstruction
end
