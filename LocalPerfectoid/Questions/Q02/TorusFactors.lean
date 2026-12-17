module

public import LocalPerfectoid.Questions.Q02.AnnulusRing

/-!
# Factoring out one torus coordinate

The support of the remaining factor is exactly the original support
with that index erased. The exponent of u on the annulus is unchanged.
-/

@[expose] public section
noncomputable section
namespace ScottishBook.Question02.Toric
open LocalPerfectoid.Sparse Carry

variable {p : ℕ} [Fact p.Prime]

def pos (p : ℕ) [Fact p.Prime] (j n : ℕ) : circle p :=
  ⟨_, (roots_disc (W_mem p j) n).1⟩

def neg (p : ℕ) [Fact p.Prime] (j n : ℕ) : circle p :=
  ⟨_, (neg_mem (roots_disc (W_mem p j) n)
    (W_root_zero p j n).1 (W_root_zero p j n).2).1⟩

theorem pos_val (j n : ℕ) :
    (pos p j n).val = (0, 0, Finsupp.single j ((p : ℚ) ^ n)⁻¹) := by
  change roots p (W j) n = _
  induction n with
  | zero => simp [roots, W]
  | succ n ih =>
    rw [roots, ih, root, pow_succ, mul_inv_rev]
    simp [Finsupp.smul_single]

theorem neg_val (j n : ℕ) :
    (neg p j n).val = (0, 0, Finsupp.single j (-((p : ℚ) ^ n)⁻¹)) := by
  change -(pos p j n).val = _
  rw [pos_val, Finsupp.single_neg]
  simp

theorem pos_neg (j n : ℕ) : pos p j n + neg p j n = 0 :=
  Subtype.ext (add_neg_cancel _)

theorem pos_height (j n : ℕ) : height (pos p j n) = 0 := by simp [height, pos_val]

omit [Fact p.Prime] in
theorem grid_sign {q : ℚ} (hp : p.Prime) (hg : InGrid p q) (h : q ≠ 0) :
    ∃ n m : ℕ, q = (↑(m + 1 : ℕ) : ℚ) * ((p : ℚ) ^ n)⁻¹ ∨
      q = (↑(m + 1 : ℕ) : ℚ) * (-((p : ℚ) ^ n)⁻¹) := by
  obtain ⟨n, k, hk⟩ := hg
  have hn := pow_ne_zero n (Nat.cast_ne_zero.mpr hp.ne_zero : (p : ℚ) ≠ 0)
  rw [Nat.cast_pow] at hk
  have he : q = (k : ℚ) * ((p : ℚ) ^ n)⁻¹ := by rw [← hk, mul_inv_cancel_right₀ hn]
  cases k with
  | ofNat k =>
    cases k with
    | zero => exact (h (by simpa using he)).elim
    | succ k => exact ⟨n, k, Or.inl (by simpa using he)⟩
  | negSucc k => exact ⟨n, k, Or.inr (by rw [he]; simp; ring)⟩

def erase (x : circle p) (j : ℕ) : circle p :=
  ⟨(x.val.1, x.val.2.1, x.val.2.2.erase j), x.property.1, x.property.2.1, x.property.2.2.1,
    fun k ↦ by
      by_cases h : k = j
      · subst k; rw [Finsupp.erase_same]; exact grid_zero _
      · rw [Finsupp.erase_ne h]; exact x.property.2.2.2 k⟩

omit [Fact p.Prime] in
theorem erase_support (x : circle p) (j : ℕ) :
    (erase x j).val.2.2.support = x.val.2.2.support.erase j := Finsupp.support_erase

theorem split_index (x : circle p) {j : ℕ} (hj : j ∈ x.val.2.2.support) :
    ∃ n m : ℕ, x = erase x j + (m + 1) • pos p j n ∨ x = erase x j + (m + 1) • neg p j n := by
  obtain ⟨n, m, he⟩ := grid_sign Fact.out (x.property.2.2.2 j) (Finsupp.mem_support_iff.mp hj)
  refine ⟨n, m, ?_⟩
  have ha : x.val = (erase x j).val + (0, 0, Finsupp.single j (x.val.2.2 j)) := by
    exact Prod.ext (add_zero _).symm
      (Prod.ext (add_zero _).symm (Finsupp.erase_add_single _ _).symm)
  rcases he with he | he
  · left
    apply Subtype.ext
    change x.val = (erase x j).val + (m + 1) • (pos p j n).val
    rw [he] at ha
    simpa [pos_val, Prod.smul_mk, Finsupp.smul_single, nsmul_eq_mul] using ha
  · right
    apply Subtype.ext
    change x.val = (erase x j).val + (m + 1) • (neg p j n).val
    rw [he] at ha
    simpa [neg_val, Prod.smul_mk, Finsupp.smul_single, nsmul_eq_mul] using ha

variable {K F : Type} [NontriviallyNormedField K] [NontriviallyNormedField F]
    {e : GaussMap K M F} [IsAlgClosed K]

omit [Fact p.Prime] [IsAlgClosed K] in
theorem z_pow (e : GaussMap K M F) (x : circle p) (n : ℕ) :
    z e p (n • x) = z e p x ^ n := by
  induction n with
  | zero => rw [zero_smul, pow_zero, mono_zero]
  | succ n ih => rw [succ_nsmul, mono_add, ih, pow_succ]

namespace ChangeSystem
variable (S : ChangeSystem e p)

def unit (j n : ℕ) : (D e p)ˣ := torus e p j n * (S.atIndex j).x n

theorem assigned (i : circle p) (n : ℕ) : S.unit (code p i) n = (S.T i).W n := by
  rw [unit, S.at_assigned, ratio]
  change torus e p (code p i) n * ((S.T i).W n * ((S.T i).w n)⁻¹) = _
  rw [(S.data i).1]
  change torus e p (code p i) n * ((S.T i).W n * (torus e p (code p i) n)⁻¹) = _
  rw [mul_left_comm, mul_inv_cancel, mul_one]

theorem unchanged (j n : ℕ) (h : ¬∃ i, code p i = j) :
    S.unit j n = torus e p j n := by rw [unit, S.at_other j h, mul_one]

theorem m_pos (j n : ℕ) : S.m (pos p j n) = (S.unit j n : D e p) := by
  have h : (pos p j n).val.2.2.support ⊆ {j} := by
    rw [pos_val]
    exact Finsupp.support_single_subset
  rw [m, S.factor_on _ h, Finset.prod_singleton]
  have he : (pos p j n).val.2.2 j = ((p : ℚ) ^ n)⁻¹ := by simp [pos_val]
  rw [he, Chain.root]
  rfl

theorem m_neg (j n : ℕ) : S.m (neg p j n) = (↑(S.unit j n)⁻¹ : D e p) := by
  apply (S.unit j n).isUnit.mul_right_inj.mp
  rw [Units.mul_inv, ← S.m_pos, ← S.m_add, pos_neg, S.m_zero]

end ChangeSystem
end ScottishBook.Question02.Toric
end
end
