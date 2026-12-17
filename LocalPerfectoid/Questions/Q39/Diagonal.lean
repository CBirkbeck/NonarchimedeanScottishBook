module

public import LocalPerfectoid.Questions.Q39.Finite

/-! # Recovering arbitrary source levels from level one

The new list has labels (i,v) where v is a word of length N-m. Keep just
the constant word at i and multiply once by the missing h-powers. -/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts
open IsLocalization
variable {R α β : Type*} [CommRing R] {k m n : ℕ} (f : α → R)
variable (h : β → R) {N : ℕ}

def repeatIndex (m N : ℕ) (p : α × β) :
    (α × (Fin (N - m) → α)) × β := ((p.1, fun _ ↦ p.1), p.2)

theorem repeat_weight (hm : m ≤ N) (hN : 1 ≤ N) (p : α × β) :
    combine f h p ^ N = combine (diagonal f m N) h (repeatIndex m N p) ^ 1 *
      h p.2 ^ (N - 1) := by
  simp only [repeatIndex, diagonal, combine, words, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, pow_one, mul_pow, ← pow_add, Nat.add_sub_of_le hm]
  rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel hN]

def repeatPull (m N k : ℕ) :=
  pull (repeatIndex (α := α) m N) (fun p ↦ h p.2 ^ (N - 1)) k

theorem repeat_mem [Fintype α] (hm : m ≤ N) (hN : 1 ≤ N)
    (hc : (m - 1) * Fintype.card α < N)
    {y : Cochains R ((α × (Fin (N - m) → α)) × β) k}
    (hy : y ∈ terms (combine (diagonal f m N) h) 1 k) :
    repeatPull (α := α) h m N k y ∈ terms (combine f h) N k := by
  refine ⟨hy.1.pullback _ _, ?_⟩
  intro t
  have he := hy.2 (repeatIndex m N ∘ t)
  rw [span_combine, span_diagonal f hm hc, Nat.mul_one, mul_pow, ← pow_mul, Nat.mul_comm N] at he
  have hp := Ideal.pow_mem_pow (den_mem h (Prod.snd ∘ t)) (N - 1)
  rw [span_combine, mul_pow]
  rw [← pow_mul] at hp
  have he' := Ideal.mul_mem_mul hp he
  unfold ideal at he'
  rw [mul_left_comm (_ ^ (k * (N - 1))) (_ ^ (k * N)), ← pow_add, ← Nat.mul_succ,
    Nat.succ_eq_add_one,
    Nat.sub_add_cancel hN] at he'
  simp only [repeatPull, pull_apply, Finset.prod_pow]
  exact he'

theorem repeat_composite (_hm : m ≤ N) (hN : 1 ≤ N) (x : Cochains R α k) :
    repeatPull (α := α) h m N k (productPull (diagonal f m N) h 1 1 k
      (diagonalPull f m N k x)) = productPull f h m N k x := by
  funext t
  simp only [repeatPull, productPull, diagonalPull, pull_apply, repeatIndex, Function.comp_apply,
    words, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.sub_self, pow_zero,
    one_mul, pow_one, Finset.prod_mul_distrib, Finset.prod_pow]
  rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hN]
  rw [← mul_assoc, mul_comm (_ ^ N)]
  rfl

theorem recover_source [Fintype α] (w : R) (hm : m ≤ N) (hN : 1 ≤ N)
    (hc : (m - 1) * Fintype.card α < N) (k : ℕ)
    (ht : ∀ x, w • refineClasses (diagonal f m N) h (le_refl 1) k x = 0) :
    ∀ x, w • refineClasses f h hm k x = 0 := by
  apply (refinement_equations ..).mpr
  intro x hx hd
  have hz := diagonalPull_cycles f hm hc (x := x) ⟨hx, hd⟩
  obtain ⟨y, hy, he⟩ := (refinement_equations ..).mp ht _ hz.1 hz.2
  refine ⟨_, repeat_mem f h hm hN hc hy, ?_⟩
  unfold repeatPull
  rw [differential_pull (repeatIndex m N) (fun p ↦ h p.2 ^ (N - 1))
    (fun t ↦ combine (diagonal f m N) h t ^ 1) (fun p ↦ combine f h p ^ N)
    (repeat_weight f h hm hN), he, map_smul]
  exact congrArg (w • ·) (repeat_composite f h hm hN x)

end ScottishThirtyNine.Charts
end
