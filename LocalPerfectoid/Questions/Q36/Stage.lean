module

public import LocalPerfectoid.Questions.Q36.Avoid

/-! # Algebraic approximants with uniformly separated inverse images -/

@[expose] public section
noncomputable section
namespace ScottishBookTame.Escape
open Polynomial

variable {K : Type} [NormedField K] [IsUltrametricDist K]
    {p : ℕ} [hp : Fact p.Prime] [CharP K p] {n b c : ℕ} {P : K[X]}
    {x t : K} (ht : 0 < ‖t‖) (ht' : ‖t‖ < 1)

structure Stage (p : ℕ) (t : K) (a : ℕ → K) (n : ℕ) where
  b : ℕ
  P : K[X]
  x : K
  bound : b + n + 4 ≤ 4 * p ^ n
  deriv : P.derivative = X ^ (p ^ 2 * b)
  definedOver : ∃ Q : (Subfield.closure ({t} : Set K))[X],
    Q.map (algebraMap (Subfield.closure ({t} : Set K)) K) = P
  natural : ∀ (e : K ≃+* K) (z : K), e (P.eval z) = P.eval (e z)
  size : ‖x‖ = ‖t‖
  root : P.eval x = t ^ (p ^ n)
  avoids : ∀ i, i < n → ‖t‖ ^ degree p b ≤ ‖P.eval t - (a i) ^ (p ^ n)‖

namespace Stage

variable {a : ℕ → K}

omit [IsUltrametricDist K] [CharP K p] hp in
lemma algebraic (s : Stage p t a n) : IsAlgebraic (Subfield.closure ({t} : Set K)) s.x := by
  let E := Subfield.closure ({t} : Set K)
  let u : E := ⟨t, Subfield.subset_closure (Set.mem_singleton _)⟩
  obtain ⟨Q, hQ⟩ := s.definedOver
  have h : (Q - C (u ^ (p ^ n))).map (algebraMap E K) = s.P - C (t ^ (p ^ n)) := by
    rw [Polynomial.map_sub, hQ, map_C, map_pow]
    rfl
  refine ⟨Q - C (u ^ (p ^ n)), ?_, ?_⟩
  · intro hz
    rw [hz, Polynomial.map_zero] at h
    have hd := congrArg derivative h
    rw [map_zero, map_sub, derivative_C, sub_zero, s.deriv] at hd
    exact (pow_ne_zero _ X_ne_zero) hd.symm
  rw [aeval_def, ← eval_map, h, eval_sub, eval_C, s.root, sub_self]

include ht ht' in
lemma successor [IsAlgClosed K] (s : Stage p t a n) :
    ∃ z : Stage p t a (n + 1), ‖s.x - z.x‖ < ‖t‖ ^ (n + 2) := by
  obtain ⟨c, hc, hc', ha⟩ := avoid ht ht' a s.avoids
  obtain ⟨y, hy, hm⟩ := move ht ht' hc s.size s.root s.deriv
  refine ⟨⟨c, step p c s.P, y, budget hc' s.bound, next_derivative _ _, ?_, ?_, ?_, hy, ha⟩, hm⟩
  · obtain ⟨Q, hQ⟩ := s.definedOver
    exact ⟨step p c Q, by rw [step, Polynomial.map_add, Polynomial.map_pow,
      Polynomial.map_pow, map_X, hQ]; rfl⟩
  · intro e z
    simp only [step, eval_add, eval_pow, eval_X, map_add, map_pow, s.natural]
  · have hlt : ‖s.x - y‖ < ‖s.x‖ := by
      refine hm.trans_le ?_
      rw [s.size]
      simpa using (pow_right_strictAnti₀ ht ht').antitone (show 1 ≤ n + 2 by omega)
    have he : ‖s.x‖ = ‖y‖ := by
      have h := IsUltrametricDist.norm_eq_of_add_norm_lt_max
        (x := s.x) (y := -y) (lt_of_lt_of_le (by rwa [← sub_eq_add_neg]) (le_max_left _ _))
      simpa using h
    exact he.symm.trans s.size

include ht ht' in
omit [IsUltrametricDist K] in
lemma separate (s : Stage p t a n) (e : K ≃+* K) (he : e t = s.x)
    (i : ℕ) (hi : i < n) : ‖t‖ ^ (p ^ 2 * 4 + 1) ≤ ‖e.symm t - a i‖ := by
  have hy : (e.symm t) ^ (p ^ n) = s.P.eval t := by
    apply e.injective
    rw [map_pow, RingEquiv.apply_symm_apply, s.natural, he, s.root]
  apply (pow_le_pow_iff_left₀ (pow_nonneg ht.le _) (norm_nonneg _)
    (pow_ne_zero n hp.out.ne_zero)).mp
  rw [← norm_pow (e.symm t - a i), sub_pow_char_pow, hy, ← pow_mul]
  exact ((pow_right_strictAnti₀ ht ht').antitone (degree_le s.bound)).trans (s.avoids i hi)

end Stage
end ScottishBookTame.Escape
end
