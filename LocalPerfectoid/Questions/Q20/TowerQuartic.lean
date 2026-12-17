module
public import LocalPerfectoid.Questions.Q20.TowerPower
public import LocalPerfectoid.Questions.Q20.TowerArithmetic

/-! # Adjoining a root of a monic equation of degree at most four -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Solvable
open Function

open TauCeti TauCeti.Huber TauCeti.Perfectoid Polynomial

variable {p : ℕ} [hp : Fact p.Prime] {A : Type} [CommRing A]
    [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A]
    [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A]
variable {B : Type} [CommRing B] [Algebra A B]

include hp in
/-- The coefficients may be split by different solvable algebras.
Their labels need agree only after passing to a common overring. -/
theorem Split.quartic [IsReduced B] {n : ℕ} (hn : n ≤ 4) (x : B) (a : Fin n → B)
    (ha : ∀ i, Split (A := A) (a i)) (hx : x ^ n = ∑ i, a i * x ^ i.val) :
    Split (A := A) x := by
  classical
  obtain ⟨D, m, y, hy⟩ := Split.simultaneous (p := p) ha
  let F (t : ∀ i, Fin (m i)) : D.R[X] := X ^ n - ∑ i, C (y i (t i)) * X ^ i.val
  have hF (t : ∀ i, Fin (m i)) : Equation p (F t) := by
    have ht := degree_sum_fin_lt (fun i ↦ y i (t i))
    apply equation
    refine Or.inl ⟨monic_X_pow_sub ht, le_trans (natDegree_sub_le _ _) ?_⟩
    exact max_le ((natDegree_X_pow_le _).trans hn)
      ((natDegree_le_iff_degree_le.mpr ht.le).trans hn)
  apply split_equations D x F hF
  intro K _ f g hfg
  choose t ht using fun i ↦ hy i K f g hfg
  refine ⟨t, ?_⟩
  unfold F
  rw [eval₂_sub, eval₂_pow, eval₂_X, ← map_pow, hx, map_sum]
  change _ - eval₂RingHom g (f x) _ = 0
  rw [_root_.map_sum, sub_eq_zero]
  apply Finset.sum_congr rfl
  intro i _
  change f (a i * x ^ i.val) = eval₂ g (f x) _
  rw [eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, map_mul, map_pow, ht]

end ScottishTwenty.Solvable
end
