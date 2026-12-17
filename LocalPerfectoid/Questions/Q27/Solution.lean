module

public import LocalPerfectoid.Questions.Q27.Challenge
public import LocalPerfectoid.Questions.Q27.Integral
public import LocalPerfectoid.Questions.Q27.Data

/-! # Unbounded integral cohomology on a seminormal Tate algebra -/

public section
open TauCeti.Huber ScottishTwentySeven

namespace LocalPerfectoid.ScottishBook

/-- Over every complete nontrivially valued nonarchimedean field,
there is a reduced Swan-seminormal stably uniform Tate algebra
with unbounded torsion in ordinary first integral cohomology. -/
theorem problem27 (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] :
    ∃ (A : Type) (_ : NormedCommRing A) (_ : NormOneClass A) (_ : IsUltrametricDist A)
      (_ : CompleteSpace A) (_ : NormedAlgebra K A) (_ : IsTateRing A),
      IsStablyUniform A ∧ ¬ IsNoetherianRing A ∧ IsReduced A ∧
        (∀ x y : A, x ^ 3 = y ^ 2 → ∃ z : A, z ^ 2 = x ∧ z ^ 3 = y) ∧
        ∀ P : PairOfDefinition A, _root_.ScottishBook.Question27.Unbounded P := by
  obtain ⟨A, iA, iN, iU, iC, iK, iT, hn, hs, hp, hstable, h⟩ := example_data K
  exact ⟨A, iA, iN, iU, iC, iK, iT, hstable, hn, reduced A hp, hs, unbounded_integral K A hp h⟩

end LocalPerfectoid.ScottishBook

namespace ScottishBook.Question27

theorem solution : Statement := by
  intro K _ _ _
  exact LocalPerfectoid.ScottishBook.problem27 K

end ScottishBook.Question27
