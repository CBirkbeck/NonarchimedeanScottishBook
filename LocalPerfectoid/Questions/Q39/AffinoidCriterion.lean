module

public import LocalPerfectoid.Questions.Q39.AdicCriterion
public import LocalPerfectoid.Questions.Q39.Affinoid

/-! # Denominator one on a Tate affinoid

The presentation supplies the open subring, its coherence, the pair
of definition and the sheaf condition. Its adic space is the one for
the canonical plus-ring, by integral closure.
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

set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 60000

/-- The same proposed power occurs on both sides. -/
theorem power_iff_equations (N j : ℕ) :
    (∀ k : Fin (j+1), ∀ z : H q hq hϖ (k.val+1), (coeff q ϖ)^N • z = 0) ↔
      Equations (coeff q ϖ) ((coeff q ϖ)^N) (j+1) := by
  have : IsTateRing B := IsTateRing.of_normedAlgebra K B
  have := coherent q hϖ
  exact (Thick.range_iff_point (powerBounded q hq) (pair_le q hq hϖ)
    (isSheaf q hq hϖ) (pseudo q hϖ) (isOpen_model q hq) N j).trans
      ((point_iff_one ..).trans (equations_iff ..).symm)

/-- The annihilator condition in any finite initial range, using just
the image of the integral Tate algebra and the chosen scalar. -/
theorem bounded_iff_equations (j : ℕ) :
    (∀ k : Fin j, ∃ u : model q, IsPseudoUniformizer (u : B) ∧
      ∀ z : H q hq hϖ (k.val+1), u • z = 0) ↔
        ∃ N : ℕ, Equations (coeff q ϖ) ((coeff q ϖ)^N) j := by
  have : IsTateRing B := IsTateRing.of_normedAlgebra K B
  have := coherent q hϖ
  exact adic_iff_equations (powerBounded q hq) (pair_le q hq hϖ)
    (isSheaf q hq hϖ) (pseudo q hϖ) (isOpen_model q hq) j

end ScottishThirtyNine.Charts.Affinoid
end
