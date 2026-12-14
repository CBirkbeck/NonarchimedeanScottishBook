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
# Problem 36: what algebraicity of the parameter image does and does not imply

Everything specific to the field in this question is defined below. The base
is `𝔽_p((X))` with parameter norm `1/2`; `K p` is the completion of its normed
algebraic closure. The completed tame subfield is defined by the topological
closure of finite separable intermediate extensions with ramification index
prime to `p`, not by a condition on their extension degrees.

After existence and uniqueness of that subfield, the target makes three
separate assertions. Algebraicity of `f(t)` over it is not necessary for a
continuous endomorphism to be bijective. It is sufficient for a continuous
endomorphism to come from an automorphism with continuous inverse. Without
continuity, algebraicity of the parameter image is not sufficient for
bijectivity. Each universal assertion and its negation is written explicitly.

All maps are arbitrary unital ring endomorphisms of `K p`; none is required to
fix the Laurent series base. `IsAlgebraic E x` is the standard statement that
`x` satisfies a nonzero polynomial with coefficients in the subfield `E`.
The target does not silently substitute base-linear maps or assume continuity
in its final, abstract-endomorphism clause.

## The problem as posed

Problem 36 of Kedlaya's *Nonarchimedean Scottish Book*, proposed by Kiran
Kedlaya, 5 February 2021 (wording lightly edited):

Let `K` be a completed algebraic closure of `𝔽_p((t))`, and let `f: K → K` be an
endomorphism. Under what conditions is `f` an isomorphism? In particular, is it
necessary or sufficient that `f(t)` is algebraic over the completion of the
maximal tame extension of `𝔽_p((t))`?

## What was known before

Nonsurjective examples exist (Matignon–Reversat,
<https://www.math.u-bordeaux.fr/~mmatigno/MR-JAl.pdf>; Kedlaya–Temkin,
arXiv:1506.00742). For the completed perfect closure, the automorphisms are
exactly the composites of a power of Frobenius with an automorphism of
`𝔽_p((t))` (Kedlaya, arXiv:1602.09051). Temkin (arXiv:1610.09162) showed that
the analytic algebraically closed subfields of `K` are totally ordered by
inclusion, which constrains the image of `f`. We found no earlier result on the
tame condition.

These are earlier results and comments, not claims of this file. Sources and
search limits are in `LocalPerfectoid/Questions/README.md`.
-/

@[expose] public section
noncomputable section

namespace ScottishBook.Question36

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

/-- The three precise algebraicity tests for continuous and abstract endomorphisms. -/
def Statement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], (∃! E : Subfield (K p), IsCompletedTame p E) ∧
    ∀ E : Subfield (K p), IsCompletedTame p E →
      (¬ (∀ f : K p →+* K p, Continuous f → Function.Bijective f →
          IsAlgebraic E (f (t p)))) ∧
      (∀ f : K p →+* K p, Continuous f → IsAlgebraic E (f (t p)) →
        ∃ e : K p ≃+* K p, e.toRingHom = f ∧ Continuous e ∧ Continuous e.symm) ∧
      (¬ (∀ f : K p →+* K p, IsAlgebraic E (f (t p)) → Function.Bijective f))

end ScottishBook.Question36
end
