module

public import Mathlib.Algebra.Polynomial.Module.AEval
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# Locally nilpotent polynomial action for Problem 9

Index the entries of the direct sum of blocks of lengths 1, 2, ... by pairs
of natural numbers. The entry at `(i,j)` lies in the block of length
`i+j+1`. Multiplication by `X` moves it to `(i+1,j-1)`, or kills it if
`j=0`. In particular the action is locally nilpotent with unbounded
nilpotence order when the coefficient module is nonzero.
-/

@[expose] public section

open Polynomial
namespace ScottishNine
noncomputable section

variable {S M : Type} [CommRing S] [AddCommGroup M] [Module S M]

/-- Right shift along each finite block, discarding the last entry. -/
def nineRight (S M : Type) [CommRing S] [AddCommGroup M] [Module S M] :
    (ℕ × ℕ →₀ M) →ₗ[S] (ℕ × ℕ →₀ M) :=
  Finsupp.lsum S fun
    | (_, 0) => 0
    | (i, j+1) => Finsupp.lsingle (i+1, j)

/-- The direct sum of the finite shift blocks. -/
abbrev NineShift (S M : Type) [CommRing S] [AddCommGroup M] [Module S M] :=
  Module.AEval' (nineRight S M)

namespace NineShift

private abbrev ofFinsupp : (ℕ × ℕ →₀ M) ≃ₗ[S] NineShift S M :=
  Module.AEval'.of (nineRight S M)

private abbrev entry (i j : ℕ) : NineShift S M →ₗ[S] M :=
  (Finsupp.lapply (i,j)).comp ofFinsupp.symm.toLinearMap

private abbrev cell (i j : ℕ) : M →ₗ[S] NineShift S M :=
  ofFinsupp.toLinearMap.comp (Finsupp.lsingle (i,j))

private theorem cell_formula (i j : ℕ) (m : M) :
    cell i j m = (ofFinsupp (S := S)) (Finsupp.single (i,j) m) := rfl

private theorem X_cell_zero (i : ℕ) (m : M) :
    (X : S[X]) • cell (S := S) i 0 m = 0 := by
  rw [cell_formula, Module.AEval'.X_smul_of]
  simp [nineRight, Finsupp.lsum_single]
  rfl

private theorem X_cell_succ (i j : ℕ) (m : M) :
    (X : S[X]) • cell (S := S) i (j+1) m = cell (i+1) j m := by
  rw [cell_formula, Module.AEval'.X_smul_of, cell_formula]
  simp [ofFinsupp, nineRight, Finsupp.lsum_single]
  rfl

private theorem entry_X (m : NineShift S M) (i j : ℕ) :
    entry i j ((X : S[X]) • m) =
      if 1 ≤ i then entry (i-1) (j+1) m else 0 := by
  obtain ⟨v, rfl⟩ := ofFinsupp.surjective m
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, smul_add, map_add, ha, hb, map_add]
    split <;> simp
  | single a b =>
    obtain ⟨k, l⟩ := a
    rw [← cell_formula]
    cases l with
    | zero =>
      rw [X_cell_zero, map_zero]
      split
      · change (0 : M) = (Finsupp.single (k,0) b) (i-1,j+1)
        simp
      · rfl
    | succ l =>
      rw [X_cell_succ]
      change (Finsupp.single (k+1,l) b) (i,j) =
        if 1 ≤ i then (Finsupp.single (k,l+1) b) (i-1,j+1) else 0
      cases i <;> simp [Finsupp.single_apply]

private theorem entry_X_pow (m : NineShift S M) (d i j : ℕ) :
    entry i j ((X : S[X]) ^ d • m) =
      if d ≤ i then entry (i-d) (j+d) m else 0 := by
  induction d generalizing i j with
  | zero => simp
  | succ d ih =>
    rw [pow_succ', mul_smul, entry_X]
    cases i with
    | zero => simp
    | succ i =>
      simp only [Nat.succ_le_succ_iff, Nat.zero_le, ite_true, Nat.sub_zero, ih,
        Nat.succ_sub_succ_eq_sub]
      rw [show j + 1 + d = j + (d+1) by omega]

private def pull (d : ℕ) (v : ℕ × ℕ →₀ M) : ℕ × ℕ →₀ M :=
  Finsupp.onFinset (v.support.image fun a => (a.1-d, a.2+d))
    (fun a => if d ≤ a.2 then v (a.1+d, a.2-d) else 0) (by
      rintro ⟨i,j⟩ hn
      change (if d ≤ j then v (i+d,j-d) else 0) ≠ 0 at hn
      split at hn
      · rename_i h
        exact Finset.mem_image.mpr ⟨(i+d,j-d), Finsupp.mem_support_iff.mpr hn, by
          simp [Nat.sub_add_cancel h]⟩
      · contradiction)

end NineShift

open NineShift

/-- Injectivity of a scalar descends modulo every power of the shift. -/
theorem shift_inj (X₀ : S) (h : Function.Injective (fun m : M => X₀ • m)) (d : ℕ)
    (m n : NineShift S M) (he : C X₀ • m = (X : S[X]) ^ d • n) :
    ∃ u : NineShift S M, m = (X : S[X]) ^ d • u := by
  refine ⟨ofFinsupp (pull d (ofFinsupp.symm m)), ?_⟩
  apply ofFinsupp.symm.injective
  apply Finsupp.ext
  rintro ⟨i,j⟩
  change entry i j m = entry i j ((X : S[X]) ^ d • (ofFinsupp (S := S) (pull d (ofFinsupp.symm m))))
  rw [entry_X_pow]
  split
  · rename_i hdi
    change entry i j m = pull d (ofFinsupp.symm m) (i-d,j+d)
    simp only [pull, Finsupp.onFinset_apply, Nat.le_add_left, ite_true, Nat.add_sub_cancel,
      Nat.sub_add_cancel hdi]
    rfl
  · rename_i hdi
    have hh := congrArg (entry i j) he
    rw [Module.AEval.C_smul, map_smul, entry_X_pow, ite_eq_right hdi] at hh
    apply h
    simpa using hh

/-- Non-surjectivity of a scalar persists on every graded piece. -/
theorem shift_miss (X₀ : S) (h : ¬ Function.Surjective (fun m : M => X₀ • m)) (d : ℕ) :
    ∃ m : NineShift S M, ∀ n u : NineShift S M,
      (X : S[X]) ^ d • m ≠ C X₀ • n + (X : S[X]) ^ (d+1) • u := by
  obtain ⟨b, hb⟩ := not_forall.mp h
  refine ⟨cell 0 d b, ?_⟩
  intro n u he
  have hh := congrArg (entry d 0) he
  rw [entry_X_pow, ite_eq_left le_rfl, Nat.sub_self, zero_add, map_add, Module.AEval.C_smul,
    map_smul, entry_X_pow, ite_eq_right (Nat.not_succ_le_self _), add_zero] at hh
  apply hb
  refine ⟨entry d 0 n, hh.symm.trans ?_⟩
  exact Finsupp.single_eq_same

namespace NineShift

/-- The image of multiplication by f together with the f-power torsion. -/
private def divisible (f : S[X]) : Submodule S[X] (NineShift S M) where
  carrier := {m | ∃ k : ℕ, ∃ n : NineShift S M, f ^ k • (f • n - m) = 0}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro m₁ m₂ ⟨k₁, n₁, h₁⟩ ⟨k₂, n₂, h₂⟩
    refine ⟨k₁+k₂, n₁+n₂, ?_⟩
    rw [smul_add, add_sub_add_comm, smul_add, pow_add, mul_smul, mul_smul, h₂,
      smul_comm, h₁, smul_zero, smul_zero, zero_add]
  smul_mem' := by
    rintro r m ⟨k, n, hn⟩
    refine ⟨k, r • n, ?_⟩
    rw [smul_comm f r, ← smul_sub, smul_comm (f ^ k) r, hn, smul_zero]

/-- If the constant coefficient acts nilpotently on a vector, f acts
nilpotently on every copy of the vector in a finite block. -/
private theorem nil_cell (f : S[X]) (i j : ℕ) (m : M) (k : ℕ)
    (hk : f.coeff 0 ^ k • m = 0) :
    ∃ e : ℕ, f ^ e • cell (S := S) i j m = 0 := by
  obtain ⟨g, hg⟩ := X_dvd_sub_C (p := f ^ k)
  rw [← constantCoeff_apply, map_pow, constantCoeff_apply, mul_comm] at hg
  have hstep (a b : ℕ) :
      f ^ k • cell (S := S) a b m = g • (X : S[X]) • cell (S := S) a b m := by
    erw [← mul_smul, ← hg, sub_smul, Module.AEval.C_smul]
    rw [← map_smul (cell (S := S) a b) (f.coeff 0 ^ k), hk, map_zero, sub_zero]
  induction j generalizing i with
  | zero =>
    exact ⟨k, by rw [hstep, X_cell_zero, smul_zero]⟩
  | succ j ih =>
    obtain ⟨e, he⟩ := ih (i+1)
    refine ⟨e+k, ?_⟩
    rw [pow_add, mul_smul, hstep, X_cell_succ, smul_comm, he, smul_zero]

private theorem cell_step (f : S[X])
    (h : ∀ m : M, ∃ k : ℕ, ∃ n : M, f.coeff 0 ^ k • (f.coeff 0 • n - m) = 0)
    (i j : ℕ) (m : M)
    (hx : ∀ n : M, (X : S[X]) • cell (S := S) i j n ∈ divisible f) :
    cell (S := S) i j m ∈ divisible f := by
    obtain ⟨k, n, hn⟩ := h m
    obtain ⟨g, hg⟩ := X_dvd_sub_C (p := f)
    rw [mul_comm] at hg
    have hc : C (f.coeff 0) • cell (S := S) i j n ∈ divisible f := by
      have hf : f • cell (S := S) i j n ∈ divisible f :=
        ⟨0, cell i j n, by simp⟩
      have h₁ := (divisible f).sub_mem hf ((divisible f).smul_mem g (hx n))
      erw [← mul_smul, ← hg, sub_smul, sub_sub_cancel] at h₁
      exact h₁
    obtain ⟨e, he⟩ := nil_cell f i j _ k hn
    have ht : C (f.coeff 0) • cell (S := S) i j n - cell (S := S) i j m ∈ divisible f := by
      rw [Module.AEval.C_smul, ← map_smul, ← map_sub]
      exact ⟨e, 0, by rw [smul_zero, zero_sub, smul_neg, he, neg_zero]⟩
    simpa only [sub_sub_cancel] using (divisible f).sub_mem hc ht

private theorem cell_divisible (f : S[X])
    (h : ∀ m : M, ∃ k : ℕ, ∃ n : M, f.coeff 0 ^ k • (f.coeff 0 • n - m) = 0)
    (i j : ℕ) (m : M) : cell (S := S) i j m ∈ divisible f := by
  induction j generalizing i m with
  | zero =>
    apply cell_step f h
    intro n
    rw [X_cell_zero]
    exact (divisible f).zero_mem
  | succ j ih =>
    apply cell_step f h
    intro n
    rw [X_cell_succ]
    exact ih _ _

end NineShift

/-- Divisibility up to power torsion lifts from the constant coefficient
on M to polynomial action on the direct sum of shift blocks. -/
theorem shift_inv (f : S[X])
    (h : ∀ m : M, ∃ k : ℕ, ∃ n : M, f.coeff 0 ^ k • (f.coeff 0 • n - m) = 0)
    (m : NineShift S M) : ∃ k : ℕ, ∃ n : NineShift S M, f ^ k • (f • n - m) = 0 := by
  change m ∈ divisible f
  obtain ⟨v, rfl⟩ := ofFinsupp.surjective m
  induction v using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact (divisible f).zero_mem
  | add a b ha hb => rw [map_add]; exact (divisible f).add_mem ha hb
  | single a b => exact cell_divisible f h a.1 a.2 b

end
end ScottishNine
