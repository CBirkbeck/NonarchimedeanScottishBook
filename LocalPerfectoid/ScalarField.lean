module

public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Topology.Algebra.Valued.NormedValued
public import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Analysis.Normed.Algebra.Ultra
public import Mathlib.FieldTheory.Perfect
public import Mathlib.Algebra.Field.ZMod

/-!
# A nontrivially normed perfect field in prime characteristic

Equip the Laurent series field over the prime field with the norm of its
discrete valuation. Its completeness allows the spectral norm to extend
that norm to the algebraic closure, where Frobenius is surjective.
-/

public section
namespace LocalPerfectoid.Sparse
open WithZero

private theorem exists_rank_one (k : Type) [Field k] :
    Nonempty (Valued.v (R := LaurentSeries k)).RankOne := by
  have : (Valued.v (R := LaurentSeries k)).IsNontrivial := by
    obtain ⟨x, hx⟩ := LaurentSeries.valuation_surjective k (exp (1 : ℤ))
    exact ⟨x, by rw [hx]; exact exp_ne_zero, by rw [hx]; simp⟩
  apply Valuation.nonempty_rankOne_iff_mulArchimedean.mpr
  exact MulArchimedean.comap MonoidWithZeroHom.ValueGroup₀.embedding.toMonoidHom
    MonoidWithZeroHom.ValueGroup₀.embedding_strictMono

private theorem exists_over_complete (p : ℕ) [Fact p.Prime] (L : Type)
    [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L] [CharP L p] :
    ∃ (K : Type) (_ : NontriviallyNormedField K) (_ : IsUltrametricDist K)
      (_ : CharP K p), PerfectRing K p := by
  let K := AlgebraicClosure L
  let : NontriviallyNormedField K := spectralNorm.nontriviallyNormedField L K
  let : NormedAlgebra L K := spectralNorm.normedAlgebra L K
  let : IsUltrametricDist K := IsUltrametricDist.of_normedAlgebra L
  let : CharP K p := ((algebraMap L K).charP_iff (algebraMap L K).injective p).mp inferInstance
  exact ⟨K, inferInstance, inferInstance, inferInstance, IsAlgClosed.perfectRing K p⟩

/-- The perfect scalar field needed for the characteristic-`p` construction. -/
theorem exists_scalar_field (p : ℕ) [Fact p.Prime] :
    ∃ (K : Type) (_ : NontriviallyNormedField K) (_ : IsUltrametricDist K)
      (_ : CharP K p), PerfectRing K p := by
  let L := LaurentSeries (ZMod p)
  obtain ⟨hr⟩ := exists_rank_one (ZMod p)
  let : NontriviallyNormedField L := Valued.toNontriviallyNormedField L ℤᵐ⁰
  let : CharP L p := ((algebraMap (ZMod p) L).charP_iff
    (algebraMap (ZMod p) L).injective p).mp inferInstance
  exact exists_over_complete p L

end LocalPerfectoid.Sparse
