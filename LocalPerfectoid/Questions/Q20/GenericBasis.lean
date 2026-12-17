module
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.Basis.Defs

/-! # Generic freeness for a finite module over a reduced ring

Minimize the length of a generating sublist after scalar localization.
A relation surviving on the chosen principal open permits removing another
generator after shrinking, a contradiction. No finite presentation is needed.
-/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordinary
open Function Set Submodule

variable {R C ι : Type} [CommRing R] [AddCommGroup C] [Module R C]

private lemma one_less {n : ℕ} (v : Fin (n + 1) → C) (f : Fin (n + 1) → R)
    (h : ∑ i, f i • v i = 0) (i : Fin (n + 1)) {x : C} (hx : x ∈ span R (range v)) :
    f i • x ∈ span R (range (v ∘ i.succAbove)) := by
  let L := span R (range (v ∘ i.succAbove))
  have hm (j : Fin n) : v (i.succAbove j) ∈ L := subset_span ⟨j, rfl⟩
  induction hx using span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    by_cases he : j = i
    · subst j
      rw [Fin.sum_univ_succAbove _ i] at h
      rw [eq_neg_of_add_eq_zero_left h]
      exact L.neg_mem (L.sum_mem fun j _ ↦ L.smul_mem _ (hm j))
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq he
      exact L.smul_mem _ (hm k)
  | zero => rw [smul_zero]; exact L.zero_mem
  | add _ _ _ _ hx hy => rw [smul_add]; exact L.add_mem hx hy
  | smul a x _ hx => rw [smul_comm]; exact L.smul_mem _ hx

variable [Nontrivial R]

/-- A generating sublist that is a basis after inverting a nonzero scalar.
The coefficients of any global relation are annihilated by this same scalar. -/
theorem generic_basis_of_span [Finite ι] (b : ι → C) (hb : span R (range b) = ⊤) :
    ∃ d : R, d ≠ 0 ∧ ∃ (n : ℕ) (u : Fin n → ι),
      (∀ x : C, ∃ m : ℕ, d ^ m • x ∈ span R (range (b ∘ u))) ∧
      ∀ f : Fin n → R, ∑ i, f i • b (u i) = 0 → ∀ i, d * f i = 0 := by
  classical
  let P (n : ℕ) := ∃ d : R, d ≠ 0 ∧ ∃ u : Fin n → ι,
      ∀ x : C, ∃ m : ℕ, d ^ m • x ∈ span R (range (b ∘ u))
  have hp : ∃ n, P n := by
    let := Fintype.ofFinite ι
    refine ⟨_, 1, one_ne_zero, (Fintype.equivFin ι).symm, fun x ↦ ⟨0, ?_⟩⟩
    rw [(Fintype.equivFin ι).symm.surjective.range_comp, hb]
    trivial
  obtain ⟨n, ⟨d, hd, u, hu⟩, hn⟩ := Nat.findX hp
  refine ⟨d, hd, n, u, hu, ?_⟩
  cases n with
  | zero => exact fun _ _ i ↦ Fin.elim0 i
  | succ n =>
    intro f h i
    by_contra he
    apply hn n n.lt_succ_self
    refine ⟨d * f i, he, u ∘ i.succAbove, fun x ↦ ?_⟩
    obtain ⟨m, hm⟩ := hu x
    have hw := one_less (b ∘ u) f h i hm
    refine ⟨m + 1, ?_⟩
    rw [show (d * f i) ^ (m + 1) = (d * f i ^ m) * (f i * d ^ m) by
      rw [mul_pow, pow_succ', pow_succ, mul_mul_mul_comm, ← mul_assoc, ← mul_assoc]
      ac_rfl, mul_smul, mul_smul (f i)]
    exact Submodule.smul_mem _ _ hw

theorem generic_basis [Module.Finite R C] :
    ∃ d : R, d ≠ 0 ∧ ∃ (n : ℕ) (v : Fin n → C),
      (∀ x : C, ∃ m : ℕ, d ^ m • x ∈ span R (range v)) ∧
      ∀ f : Fin n → R, ∑ i, f i • v i = 0 → ∀ i, d * f i = 0 := by
  obtain ⟨n, b, hb⟩ := Module.Finite.exists_fin (R := R) (M := C)
  obtain ⟨d, hd, m, u, hu, he⟩ := generic_basis_of_span b hb
  exact ⟨d, hd, m, b ∘ u, hu, he⟩

end ScottishTwenty.Ordinary
end
