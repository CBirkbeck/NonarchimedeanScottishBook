module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Normed.Field.Approximation
public import Mathlib.Analysis.Normed.Field.Dense
public import Mathlib.Analysis.Normed.Field.Instances
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Topology.Algebra.Valued.NormedValued
public import Mathlib.Topology.Algebra.Valued.ValuedField

@[expose] public section

/-!
# The completed algebraic closure of the Laurent series field

We need algebraic closedness in characteristic `p` and a dense subfield algebraic
over the rational function field. Both follow from the same continuity of roots
argument. It works also for purely inseparable roots.
-/

noncomputable section
namespace ScottishBookTame

open Polynomial

section Approximation

variable {F L M : Type*} [Field F] [NormedField L] [NormedField M] [Algebra F L]
  [NormedAlgebra L M] [IsAlgClosed M]

/-- Algebraic elements over `L` can be approximated over any dense subfield `F`. -/
theorem approx_algebraic (hd : DenseRange (algebraMap F L)) {a : M}
    (ha : IsAlgebraic L a) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (g : F[X]) (b : M), g.Monic ∧
      b ∈ ((g.map (algebraMap F L)).map (algebraMap L M)).roots ∧ dist a b < δ := by
  obtain ⟨f, hf, haf⟩ := ha.isIntegral
  have hd0 : f.natDegree ≠ 0 := by
    intro h
    simp [hf.natDegree_eq_zero.mp h] at haf
  have hε : 0 < (δ / max ‖a‖ 1) ^ f.natDegree / (f.natDegree + 1) := by positivity
  obtain ⟨g, hg, hdeg, hc⟩ :=
    exists_monic_and_natDegree_eq_and_norm_map_algebraMap_coeff_sub_lt hd hf hε
  obtain ⟨b, hb, hab⟩ := exists_aroots_norm_sub_lt_of_norm_coeff_sub_lt
    hε haf hf (hg.map _) (hdeg ▸ (g.natDegree_map _)) hc (IsAlgClosed.splits _)
  refine ⟨g, b, hg, hb, ?_⟩
  rw [dist_eq_norm_sub]
  rw [← Real.rpow_natCast, ← mul_comm_div, div_self, one_mul,
    ← Real.rpow_mul (div_pos hδ (by positivity)).le, mul_inv_cancel₀] at hab
  · simpa [mul_assoc, div_mul_cancel₀ _ (by positivity : 0 < max ‖a‖ 1).ne'] using hab
  · simp [hd0]
  · positivity

end Approximation

/-- Algebraic closedness ascends along dense inclusions into complete
nonarchimedean fields, including in positive characteristic. -/
theorem isAlgClosed_of_denseRange {F L : Type*} [Field F] [NontriviallyNormedField L]
    [CompleteSpace L] [IsUltrametricDist L] [Algebra F L]
    (hd : DenseRange (algebraMap F L)) [IsAlgClosed F] : IsAlgClosed L := by
  let M := AlgebraicClosure L
  let : NormedField M := spectralNorm.normedField L M
  let : NormedAlgebra L M := spectralNorm.normedAlgebra L M
  have hsurj : Function.Surjective (algebraMap L M) := by
    intro a
    change a ∈ Set.range (algebraMap L M)
    rw [← (algebraMap_isometry L M).isClosedEmbedding.isClosed_range.closure_eq]
    apply Metric.mem_closure_iff.mpr
    intro δ hδ
    obtain ⟨g, b, _, hb, hab⟩ :=
      approx_algebraic hd (Algebra.IsAlgebraic.isAlgebraic a) hδ
    rw [((IsAlgClosed.splits g).map _).roots_map, Multiset.mem_map] at hb
    obtain ⟨y, _, hy⟩ := hb
    exact ⟨b, ⟨y, hy⟩, hab⟩
  apply IsAlgClosed.of_exists_root
  intro f hf hirr
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_aeval_eq_zero M f
    (degree_ne_of_natDegree_ne (Irreducible.natDegree_pos hirr).ne')
  obtain ⟨a', rfl⟩ := hsurj a
  exact ⟨a', (algebraMap L M).injective (by simpa using ha)⟩

namespace Model

open scoped NNReal WithZero RatFunc
open MonoidWithZeroHom.ValueGroup₀

variable (p : ℕ) [Fact p.Prime]

/-- The Laurent series field over the prime field. -/
abbrev Base := LaurentSeries (ZMod p)

/-- The variable `X` in the base field. -/
def parameter : Base p := algebraMap (RatFunc (ZMod p)) (Base p) RatFunc.X

theorem parameter_val : Valued.v (parameter p) = WithZero.exp (-1 : ℤ) := by
  rw [parameter, RatFunc.coe_X, LaurentSeries.valuation_single_zpow]

theorem parameter_small : Valued.v (parameter p) < 1 := by
  rw [parameter_val, ← WithZero.exp_zero, WithZero.exp_lt_exp]
  decide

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

/-- The algebraic closure with the spectral norm. -/
abbrev AC := AlgebraicClosure (Base p)

scoped instance acNorm : NontriviallyNormedField (AC p) :=
  spectralNorm.nontriviallyNormedField (Base p) (AC p)

scoped instance acAlg : NormedAlgebra (Base p) (AC p) :=
  spectralNorm.normedAlgebra _ _

scoped instance acUltra : IsUltrametricDist (AC p) :=
  IsUltrametricDist.of_normedAlgebra (Base p)

/-- The completed algebraic closure of `𝔽_p((X))`. -/
abbrev K := UniformSpace.Completion (AC p)

/-- The distinguished element of the completed algebraic closure. -/
def t : K p := algebraMap (AC p) (K p) (algebraMap (Base p) (AC p) (parameter p))

scoped instance nontrivialNorm : NontriviallyNormedField (K p) where
  non_trivial := by
    obtain ⟨x, hx⟩ := NontriviallyNormedField.non_trivial (α := AC p)
    exact ⟨(x : K p), by simpa only [UniformSpace.Completion.norm_coe] using hx⟩

scoped instance ultra : IsUltrametricDist (K p) :=
  IsUltrametricDist.of_normedAlgebra (AC p)

scoped instance charP : CharP (K p) p := by
  let i : ZMod p →+* K p := (algebraMap (AC p) (K p)).comp
    ((algebraMap (Base p) (AC p)).comp (algebraMap (ZMod p) (Base p)))
  exact (i.charP_iff i.injective p).mp inferInstance

scoped instance algClosed : IsAlgClosed (K p) :=
  isAlgClosed_of_denseRange (F := AC p) (L := K p) UniformSpace.Completion.denseRange_coe

theorem t_pos : 0 < ‖t p‖ := by
  have h : parameter p ≠ 0 := by
    intro hh
    have hval := parameter_val p
    rw [hh, map_zero] at hval
    exact WithZero.exp_ne_zero hval.symm
  simpa [t] using norm_pos_iff.mpr h

theorem t_lt : ‖t p‖ < 1 := by
  rw [t, norm_algebraMap', norm_algebraMap']
  exact Valued.toNormedField.norm_lt_one_iff.mpr (parameter_small p)

/-- The canonical map from rational functions sends all its values into the
subfield generated over the prime field by the image of the variable. -/
theorem ratFunc_mem {L : Type*} [Field L] (i : RatFunc (ZMod p) →+* L)
    (x : RatFunc (ZMod p)) : i x ∈ Subfield.closure ({i RatFunc.X} : Set L) := by
  let S := Subfield.closure ({i RatFunc.X} : Set L)
  have hx : i RatFunc.X ∈ S := Subfield.subset_closure (Set.mem_singleton _)
  have hpoly (g : (ZMod p)[X]) : i (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) g) ∈ S := by
    induction g using Polynomial.induction_on' with
    | add g h hg hh => rw [map_add, map_add]; exact S.add_mem hg hh
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_X, map_mul, map_pow]
      refine S.mul_mem ?_ (S.pow_mem hx _)
      rw [← ZMod.natCast_zmod_val a, map_natCast, map_natCast, map_natCast]
      exact natCast_mem S _
  induction x using RatFunc.induction_on with
  | f g h _ => rw [map_div₀]; exact S.div_mem (hpoly g) (hpoly h)

/-- Algebraics over the rational function field are dense in the completed
algebraic closure of the Laurent series field. -/
theorem dense : Dense {z : K p | IsAlgebraic (Subfield.closure ({t p} : Set (K p))) z} := by
  let R := RatFunc (ZMod p)
  let i := (algebraMap (AC p) (K p)).comp
    ((algebraMap (Base p) (AC p)).comp (algebraMap R (Base p)))
  let S := Subfield.closure ({t p} : Set (K p))
  let j : R →+* S := i.codRestrict S (ratFunc_mem p i)
  apply Dense.of_closure
  have hd : Dense (Set.range (algebraMap (AC p) (K p))) :=
    UniformSpace.Completion.denseRange_coe
  refine hd.mono ?_
  rintro _ ⟨a, rfl⟩
  apply Metric.mem_closure_iff.mpr
  intro δ hδ
  have hr : DenseRange (algebraMap R (Base p)) := LaurentSeries.coe_range_dense
  obtain ⟨g, b, hg, hb, hab⟩ :=
    approx_algebraic hr (Algebra.IsAlgebraic.isAlgebraic a) hδ
  refine ⟨algebraMap (AC p) (K p) b, ?_, ?_⟩
  · change IsAlgebraic S (algebraMap (AC p) (K p) b)
    refine ⟨g.map j, (hg.map _).ne_zero, ?_⟩
    rw [← eval_map_algebraMap, Polynomial.map_map]
    have h : (algebraMap S (K p)).comp j = i := rfl
    rw [h]
    have hb' := (Polynomial.mem_roots (by exact ((hg.map _).map _).ne_zero)).mp hb
    have hzero : eval b ((g.map (algebraMap R (Base p))).map (algebraMap (Base p) (AC p))) = 0 :=
      hb'
    rw [Polynomial.map_map] at hzero
    change eval (algebraMap (AC p) (K p) b)
      (g.map ((algebraMap (AC p) (K p)).comp
        ((algebraMap (Base p) (AC p)).comp (algebraMap R (Base p))))) = 0
    rw [← Polynomial.map_map, eval_map_apply, hzero, map_zero]
  · exact ((algebraMap_isometry (AC p) (K p)).dist_eq a b).trans_lt hab

end Model
end ScottishBookTame
