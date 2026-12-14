module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Normed.Field.Approximation
public import Mathlib.Analysis.Normed.Field.Dense
public import Mathlib.Analysis.Normed.Field.Instances
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.GroupTheory.Index
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Topology.Algebra.Valued.NormedValued
public import Mathlib.Topology.Algebra.Valued.ValuedField

/-!
# Problem 23: the proposed nonsurjectivity implication is false

The ambient field `K p`, its norm, its distinguished parameter `t p`, and the
completed tame subfield are constructed in this file. Start with `𝔽_p((X))`,
normalize the parameter norm to `1/2`, extend the norm to an algebraic closure,
and complete. The completed tame field is the topological closure of the union
of finite separable intermediate extensions whose ramification index is prime
to `p`. This condition concerns the value-group index, not the extension degree.

The first conjunct asserts that this prescription determines a unique subfield.
The second negates the proposed universal implication: a continuous unital
endomorphism whose parameter image is not integral over the completed tame
field need not be nonsurjective. `IsIntegral E` means integral over the field
`E`, equivalently algebraic over it. The quantifiers range over all unital ring
endomorphisms; they need not fix the Laurent series base or its parameter.

The existing proof gives an isometric automorphism as a counterexample. That
stronger witness is not built into, or needed to interpret, this target.

## The problem as posed

Problem 23 of Kedlaya's *Nonarchimedean Scottish Book*, proposed by Kiran
Kedlaya, 28 April 2016 (wording lightly edited):

Let `K` be a completed algebraic closure of `𝔽_p((t))`, and let `f: K → K` be a
continuous endomorphism such that `f(t)` is not integral over the completion of
the maximal tamely ramified extension of `𝔽_p((t))` in `K`. Must `f` fail to be
surjective?

## What was known before

Nonsurjective continuous endomorphisms exist, by Matignon–Reversat (1984,
<https://www.math.u-bordeaux.fr/~mmatigno/MR-JAl.pdf>), Theorem 2;
Kedlaya–Temkin (arXiv:1506.00742) gave a simpler proof in this case. The
corresponding question for the completed perfect closure has a positive answer
(Kedlaya, arXiv:1602.09051).

These are earlier results and comments, not claims of this file. Sources and
search limits are in `LocalPerfectoid/Questions/README.md`.
-/

@[expose] public section
noncomputable section

namespace ScottishBook.Question23

open Polynomial
open scoped NNReal WithZero RatFunc
open MonoidWithZeroHom.ValueGroup₀

variable (p : ℕ) [Fact p.Prime]

/-- The Laurent series field `𝔽_p((X))`. -/
abbrev Base := LaurentSeries (ZMod p)

/-- Its Laurent-series parameter, the image of the rational-function variable. -/
def parameter : Base p := algebraMap (RatFunc (ZMod p)) (Base p) RatFunc.X

/-- This elementary valuation calculation fixes the normalization used below. -/
theorem parameter_val : Valued.v (parameter p) = WithZero.exp (-1 : ℤ) := by
  rw [parameter, RatFunc.coe_X, LaurentSeries.valuation_single_zpow]

theorem parameter_small : Valued.v (parameter p) < 1 := by
  rw [parameter_val, ← WithZero.exp_zero, WithZero.exp_lt_exp]
  decide

/-- The standard rank-one valuation, normalized so that the parameter has norm `1/2`. -/
scoped instance baseRankOne : Valuation.RankOne (Valued.v (R := Base p)) where
  hom' := (WithZeroMulInt.toNNReal (show (2 : ℝ≥0) ≠ 0 by norm_num)).comp embedding
  strictMono' := (WithZeroMulInt.toNNReal_strictMono (show (1 : ℝ≥0) < 2 by norm_num)).comp
    embedding_strictMono
  exists_val_nontrivial := ⟨parameter p, by rw [parameter_val]; exact WithZero.exp_ne_zero,
    (parameter_small p).ne⟩

scoped instance baseNorm : NontriviallyNormedField (Base p) :=
  Valued.toNontriviallyNormedField _ ℤᵐ⁰

scoped instance baseUltra : IsUltrametricDist (Base p) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
    (Valued.isNonarchimedean_norm _ ℤᵐ⁰)

/-- The algebraic closure of the Laurent series field. -/
abbrev AC := AlgebraicClosure (Base p)

/-- The extended norm is the spectral norm over the chosen normed base. -/
scoped instance acNorm : NontriviallyNormedField (AC p) :=
  spectralNorm.nontriviallyNormedField (Base p) (AC p)

scoped instance acAlg : NormedAlgebra (Base p) (AC p) :=
  spectralNorm.normedAlgebra _ _

scoped instance acUltra : IsUltrametricDist (AC p) :=
  IsUltrametricDist.of_normedAlgebra (Base p)

/-- The ambient field is the separated completion of that normed algebraic closure. -/
abbrev K := UniformSpace.Completion (AC p)

/-- The distinguished parameter in the completed algebraic closure. -/
def t : K p := algebraMap (AC p) (K p) (algebraMap (Base p) (AC p) (parameter p))

scoped instance nontrivialNorm : NontriviallyNormedField (K p) where
  non_trivial := by
    obtain ⟨x, hx⟩ := NontriviallyNormedField.non_trivial (α := AC p)
    exact ⟨(x : K p), by simpa only [UniformSpace.Completion.norm_coe] using hx⟩

scoped instance ultra : IsUltrametricDist (K p) :=
  IsUltrametricDist.of_normedAlgebra (AC p)

/-- The multiplicative subgroup generated by the nonzero norms of a subfield.
Here `Subgroup.closure` is algebraic subgroup generation, not topological closure. -/
def values {F : Type*} [NormedField F] (L : Subfield F) : Subgroup ℝˣ :=
  Subgroup.closure {v : ℝˣ | ∃ a ∈ L, ‖a‖ = (v : ℝ)}

/-- The completed tame field is the topological closure of all finite separable
extensions of the embedded base whose ramification index is prime to `p`.
`relIndex` is the index of the base value group in the extension value group. -/
def IsCompletedTame (E : Subfield (K p)) : Prop :=
  let F := ((algebraMap (AC p) (K p)).comp (algebraMap (Base p) (AC p))).fieldRange
  (E : Set (K p)) = closure {x | ∃ L : IntermediateField F (K p),
    FiniteDimensional F L ∧ Algebra.IsSeparable F L ∧ x ∈ L ∧
      ((values F).relIndex (values L.toSubfield)).Coprime p}

/-- The tame field exists uniquely, and the explicitly written implication in
Problem 23 is false for every prime. -/
def Statement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], (∃! E : Subfield (K p), IsCompletedTame p E) ∧
    ∀ E : Subfield (K p), IsCompletedTame p E →
      ¬ (∀ f : K p →+* K p, Continuous f →
        ¬ IsIntegral E (f (t p)) → ¬ Function.Surjective f)

end ScottishBook.Question23
end
