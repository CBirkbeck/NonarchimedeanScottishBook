module

public import LocalPerfectoid.Shared.SparseAnalytic

/-! # Clearing integral shifts of monomials -/

@[expose] public section

noncomputable section
namespace LocalPerfectoid.Sparse

variable {p : ℕ} {F : Type*} [NontriviallyNormedField F]

theorem Powers.sub_mul_pow (V : Powers F p) {i q : ℚ}
    (hi : InGrid p i) (hq : InGrid p q) (a : ℕ) :
    V.val (i - a * q) * V.val q ^ a = V.val i := by
  obtain ⟨hg, hv⟩ := V.pow hq a
  rw [← hv, ← V.add (hi.sub hg) hg, sub_add_cancel]

theorem Powers.sub_mul_signed_pow (V : Powers F p) {i : ℚ}
    (hi : InGrid p i) (a : ℕ) (s : Bool) :
    V.val (i - a * (if s then 1 else -1)) * V.val (if s then 1 else -1) ^ a = V.val i := by
  have h : InGrid p 1 := by simpa using InGrid.of_nat p 1
  apply V.sub_mul_pow hi
  split
  · exact h
  · exact h.neg

theorem Powers.sub_nat_mul_pow (V : Powers F p) {i : ℚ}
    (hi : InGrid p i) (a : ℕ) : V.val (i - a) * V.val 1 ^ a = V.val i := by
  have h : InGrid p 1 := by simpa using InGrid.of_nat p 1
  simpa using V.sub_mul_pow hi h a

end LocalPerfectoid.Sparse

