module
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # The bounded chain obstruction in the residue valuation ring -/

@[expose] public section
namespace ScottishFifteen

/-- An empty chain of cosets with summably small decrements. The two
least common multiples record the total and the weighted total. -/
structure Obstruction (p : ℕ) (V : Type) [CommRing V] where
  a : ℕ → V
  b : V
  c : V
  u : ℕ → V
  a_ne : ∀ i, a i ≠ 0
  b_ne : b ≠ 0
  c_ne : c ≠ 0
  strict : ∀ i j, i < j → a j ∣ a i ∧ ¬a i ∣ a j
  high : ∀ i, ∃ k : ℕ, b ∣ a i ^ k
  ub : ∀ i, a i * u i = c
  lcm : ∀ x : V, (∀ n : ℕ, (∏ i ∈ Finset.range n, a i) ∣ x) ↔ c ∣ x
  weighted : ∀ x : V, (∀ n : ℕ, (∏ i ∈ Finset.range n, a i ^ (p ^ (i + 1))) ∣ x) ↔ b ∣ x
  empty : ¬∃ x : V, ∀ n : ℕ, (∏ i ∈ Finset.range n, a i) ∣ x + ∑ i ∈ Finset.range n, u i

end ScottishFifteen
