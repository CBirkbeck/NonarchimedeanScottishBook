module

public import LocalPerfectoid.Questions.Q39.PlusCriterion

/-! # Comparing prescribed exponents with the presentation test

Changing the plus ring away from the canonical one costs at most one
power in either direction. For the canonical pair it costs nothing.
-/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts.Affinoid
open TauCeti TauCeti.Huber
open scoped _root_.NormedField Valued Integral

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {B : Type} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B] [CompleteSpace B]
    {d : ℕ} (q : Tate K d →ₐ[K] B) (hq : Function.Surjective q)
    {ϖ : 𝒪[K]} (hϖ : IsPseudoUniformizer (ϖ : K))
    [IsHuberRing B] (S : Pair B) (P : PairOfDefinition B) (hP : P.ringOfDefinition ≤ S.plus)

def scalar : S.plus :=
  ⟨_, S.isRingOfIntegralElements.mem_of_isTopologicallyNilpotent
    (pseudo q hϖ).isTopologicallyNilpotent⟩

omit [CompleteSpace B] in
theorem scalar_pseudo : IsPseudoUniformizer (scalar q hϖ S : B) := pseudo q hϖ

include hq in
theorem integral_plus (s : S.plus) : IsIntegral (model q) s.val := by
  change s.val ∈ (integralClosure (model q) B).toSubring
  rw [closure_model q hq]
  exact S.isRingOfIntegralElements.le_powerBoundedSubring s.property

theorem bound_iff_point (N j : ℕ) :
    (∀ k : Fin (j + 1), ∀ z : Hplus q hq S P hP (k.val + 1), (scalar q hϖ S) ^ N • z = 0) ↔
      PointTest (scalar q hϖ S) ((scalar q hϖ S) ^ N) (j + 1) := by
  have : IsTateRing B := IsTateRing.of_normedAlgebra K B
  exact Thick.range_iff_point S.isRingOfIntegralElements.isPowerBounded_of_mem hP
    (plusSheaf q hq S P hP) (scalar_pseudo q hϖ S) S.isRingOfIntegralElements.isOpen N j

theorem equations_of_bound (N j : ℕ)
    (h : ∀ k : Fin (j + 1), ∀ z : Hplus q hq S P hP (k.val + 1), (scalar q hϖ S) ^ N • z = 0) :
    Equations (coeff q ϖ) ((coeff q ϖ) ^ (N + 1)) (j + 1) := by
  have := coherent q hϖ
  rw [equations_iff, ← point_iff_one]
  exact Change.point_step_reverse S.isRingOfIntegralElements.isOpen (isOpen_model q hq)
    (scalar_pseudo q hϖ S) (b := coeff q ϖ) rfl (powerBounded q hq) (integral_plus q hq S)
    ((bound_iff_point q hq hϖ S P hP N j).mp h)

theorem bound_of_equations (N j : ℕ)
    (h : Equations (coeff q ϖ) ((coeff q ϖ) ^ N) (j + 1)) :
    ∀ k : Fin (j + 1), ∀ z : Hplus q hq S P hP (k.val + 1), (scalar q hϖ S) ^ (N + 1) • z = 0 := by
  rw [bound_iff_point]
  exact Change.point_step (isOpen_model q hq) S.isRingOfIntegralElements.isOpen
    (pseudo q hϖ) (b := scalar q hϖ S) rfl (powerBounded q hq) (integral_plus q hq S)
    (one_implies_point ((equations_iff ..).mp h))

theorem canonical_iff_equations (hQ : P.ringOfDefinition ≤ (Pair.powerBounded B).plus)
    (N j : ℕ) :
    (∀ k : Fin (j + 1), ∀ z : Hplus q hq (Pair.powerBounded B) P hQ (k.val + 1),
      (scalar q hϖ (Pair.powerBounded B)) ^ N • z = 0) ↔
      Equations (coeff q ϖ) ((coeff q ϖ) ^ N) (j + 1) := by
  have := coherent q hϖ
  rw [bound_iff_point, equations_iff, ← point_iff_one]
  refine Change.point_iff_integral (Pair.powerBounded B).isRingOfIntegralElements.isOpen
    (isOpen_model q hq) (scalar_pseudo q hϖ (Pair.powerBounded B)) (pseudo q hϖ)
    ?_ (integral_plus q hq _) rfl
  intro s
  exact isIntegral_algebraMap (R := (Pair.powerBounded B).plus) (A := B)
    (x := ⟨s.val, by
      rw [Pair.powerBounded_plus]
      exact mem_powerBoundedSubring.mpr (powerBounded q hq s.property)⟩)

end ScottishThirtyNine.Charts.Affinoid
end
