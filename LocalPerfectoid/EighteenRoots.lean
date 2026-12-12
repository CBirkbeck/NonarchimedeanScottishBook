module

public import Mathlib.RingTheory.Trace.Defs
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Matrix.Polynomial

public section
namespace ScottishEighteen
open Polynomial

/-- After specializing the base to an algebraically closed field, one list of
roots of any annihilating polynomial for x computes all its power traces.
The list counts regular representation eigenvalues with multiplicity. -/
theorem enumerate_trace (R : Type) [CommRing R] {A C K : Type}
    [CommRing A] [CommRing C] [Algebra R A] [Algebra A C] [Algebra R C]
    [IsScalarTower R A C] [Module.Free A C] [Module.Finite A C] [Field K]
    [IsAlgClosed K] [Algebra A K] [Algebra R K] [IsScalarTower R A K]
    (x : C) (g : R[X]) (hg : aeval x g = 0) :
    ∃ z : Fin (Module.finrank A C) → K, (∀ i, aeval (z i) g = 0) ∧
      ∀ k : ℕ, algebraMap A K (Algebra.trace A C (x ^ k)) = ∑ i, (z i)^k := by
  have : Nontrivial A := (algebraMap A K).domain_nontrivial
  let b := Module.finBasis A C
  let M := Algebra.leftMulMatrix b x
  let N := M.map (algebraMap A K)
  have hz : aeval N (g.map (algebraMap R K)) = 0 := by
    rw [IsScalarTower.algebraMap_eq R A K, ← Polynomial.map_map]
    dsimp only [N, M]
    rw [Matrix.aeval_map, aeval_algHom_apply, aeval_map_algebraMap, hg, map_zero,
      Matrix.map_zero _ (map_zero _)]
  obtain ⟨β, hβ⟩ := Matrix.exists_isRootEnumeration_charpoly (E := K) M
  have hroots : N.charpoly.roots = Finset.univ.val.map β := by
    dsimp only [N]
    rw [Matrix.charpoly_map, isRootEnumeration_iff.mp hβ]
  refine ⟨β, fun i => ?_, fun k => ?_⟩
  · have hi : β i ∈ spectrum K N := Matrix.mem_spectrum_iff_isRoot_charpoly.mpr
      (isRoot_of_mem_roots (by rw [hroots]; exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩))
    have he : (g.map (algebraMap R K)).eval (β i) ∈
        spectrum K (aeval N (g.map (algebraMap R K))) :=
      spectrum.subset_polynomial_aeval N _ ⟨β i, hi, rfl⟩
    rw [hz, spectrum.mem_iff, sub_zero, eval_map, ← aeval_def] at he
    exact by_contra fun h => he ((isUnit_iff_ne_zero.mpr h).map _)
  · rw [Algebra.trace_eq_matrix_trace b, map_pow, AddMonoidHom.map_trace, Matrix.map_pow]
    have h := Matrix.trace_aeval_eq_sum_roots_charpoly_of_splits
      (A := N) (IsAlgClosed.splits _) (X ^ k)
    rw [hroots, Multiset.map_map, ← Finset.sum_eq_multiset_sum] at h
    simpa only [map_pow, aeval_X, Function.comp_apply, eval_pow, eval_X] using h

end ScottishEighteen
