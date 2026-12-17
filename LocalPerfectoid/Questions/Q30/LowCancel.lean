module

public import LocalPerfectoid.Questions.Q30.RangeChart

/-!
# Cancellation for the root degree bounds

In the coefficient of degree `n` of a product, all terms except the
one involving the constant coefficient of the first factor use strictly
earlier coefficients of the second factor. The remaining multiplier
is annihilated by every root derivation.
-/

@[expose] public section
namespace ScottishThirty.Deformation.Range

variable {A : Type} [CommRing A] {d : ℕ → A →+ A}

/-- A regular scalar in the common kernel of the derivations preserves
and reflects every root degree bound. -/
theorem Low.of_mul_left {w z : A} (hw : IsLeftRegular w)
    (hd : ∀ i x y, d i (x*y) = x*d i y + y*d i x)
    (hw' : Low d 1 w) {n : ℕ} (h : Low d n (w*z)) : Low d n z := by
  have hzero (i : ℕ) : d i w = 0 := hw' i
  induction n generalizing z with
  | zero =>
    exact hw (show w * z = w * 0 by rw [mul_zero]; exact h)
  | succ n ih =>
    rw [Low] at h ⊢
    intro i
    apply ih
    simpa only [hd,hzero,mul_zero,add_zero] using h i

/-- Cancellation uses only regularity of the constant coefficient.
The coefficient ring can have zero divisors. -/
theorem low_cancel_series_of_regular
    (hd : ∀ i x y, d i (x*y) = x*d i y + y*d i x)
    (a b c : ℕ → A)
    (hc : ∀ n, c n = ∑ ij ∈ Finset.antidiagonal n, a ij.1 * b ij.2)
    (ha : IsLeftRegular (a 0)) (ha' : ∀ n, Low d (n+1) (a n))
    (hc' : ∀ n, Low d (n+1) (c n)) (n : ℕ) : Low d (n+1) (b n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    let v : ℕ × ℕ → A := fun ij ↦ a ij.1 * b ij.2
    let s := Finset.antidiagonal n
    have hm : (0,n) ∈ s := Finset.mem_antidiagonal.mpr (zero_add n)
    have ht : Low d (n+1) (∑ ij ∈ s.erase (0,n), v ij) := by
      apply Low.sum
      rintro ⟨i,j⟩ hij
      obtain ⟨hne,hij⟩ := Finset.mem_erase.mp hij
      have he : i+j = n := Finset.mem_antidiagonal.mp hij
      have hj : j < n := by
        by_contra! h
        exact hne (Prod.ext (by change i = 0; omega) (by change j = n; omega))
      exact he ▸ low_mul hd (ha' i) (ih j hj)
    have he : c n = a 0 * b n + ∑ ij ∈ s.erase (0,n), v ij :=
      (hc n).trans (Finset.add_sum_erase s v hm).symm
    apply Low.of_mul_left ha hd (ha' 0)
    simpa only [he,add_neg_cancel_right] using (hc' n).add ht.neg

theorem low_cancel_series [IsDomain A]
    (hd : ∀ i x y, d i (x*y) = x*d i y + y*d i x)
    (a b c : ℕ → A)
    (hc : ∀ n, c n = ∑ ij ∈ Finset.antidiagonal n, a ij.1 * b ij.2)
    (ha : a 0 ≠ 0) (ha' : ∀ n, Low d (n+1) (a n))
    (hc' : ∀ n, Low d (n+1) (c n)) (n : ℕ) : Low d (n+1) (b n) :=
  low_cancel_series_of_regular hd a b c hc (fun _ _ h ↦ mul_left_cancel₀ ha h) ha' hc' n

end ScottishThirty.Deformation.Range
end
