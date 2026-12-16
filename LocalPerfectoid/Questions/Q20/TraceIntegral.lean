module
public import TauCeti.LinearAlgebra.Matrix.Trace.IsIntegral
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import Mathlib.RingTheory.Trace.Basic

/-! # Trace of an integral matrix over a reduced base

The same polynomial annihilates all the eigenvalues on every geometric
fibre. Numbering those eigenvalues fibrewise gives a fixed finite sum
of integral elements in a product of fields. -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordinary
open Function Polynomial Matrix

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 240000

variable {O R : Type} [CommRing O] [CommRing R] [Algebra O R]
    {n : Type} [Fintype n] [DecidableEq n]

private theorem enumerate {K : Type} [Field K] [IsAlgClosed K] [Algebra O K]
    {M : Matrix n n K} (f : O[X]) (hf : aeval M f = 0) :
    ∃ y : Fin (Fintype.card n) → K, M.trace = ∑ i, y i ∧ ∀ i, aeval (y i) f = 0 := by
  classical
  let t := M.charpoly.roots
  have ht : t.toList.length = Fintype.card n := by
    rw [Multiset.length_toList,← M.charpoly_natDegree_eq_dim]
    exact (IsAlgClosed.splits M.charpoly).natDegree_eq_card_roots.symm
  rw [← ht]
  refine ⟨t.toList.get,?_,fun i ↦ ?_⟩
  · rw [← List.sum_ofFn,List.ofFn_get,Multiset.sum_toList,M.trace_eq_sum_roots_charpoly]
  have hμ : M.charpoly.IsRoot (t.toList.get i) :=
    isRoot_of_mem_roots (Multiset.mem_toList.mp (List.get_mem ..))
  have : Nonempty n := Fintype.card_pos_iff.mp
    (ht ▸ (show 0 < t.toList.length from (Nat.zero_le _).trans_lt i.isLt))
  have hmem : (f.map (algebraMap O K)).eval (t.toList.get i) ∈
      spectrum K (aeval M (f.map (algebraMap O K))) :=
    spectrum.subset_polynomial_aeval M _ ⟨_, Matrix.mem_spectrum_iff_isRoot_charpoly.2 hμ, rfl⟩
  rw [aeval_map_algebraMap,hf,spectrum.zero_eq,Set.mem_singleton_iff,eval_map_algebraMap] at hmem
  exact hmem

private theorem trace_integral_of_fields (ι : Type) (D : ι → Type)
    [∀ i, Field (D i)] [∀ i, IsAlgClosed (D i)]
    [∀ i, Algebra R (D i)] [∀ i, Algebra O (D i)] [∀ i, IsScalarTower O R (D i)]
    (hi : Injective (algebraMap R (∀ i, D i))) {M : Matrix n n R}
    (hM : IsIntegral O M) : IsIntegral O M.trace := by
  classical
  obtain ⟨f,hf,h⟩ := hM
  have he (i : ι) : ∃ y : Fin (Fintype.card n) → D i,
      algebraMap R (D i) M.trace = ∑ j, y j ∧ ∀ j, aeval (y j) f = 0 := by
    rw [AddMonoidHom.map_trace (algebraMap R (D i)) M]
    apply enumerate f
    let g := (IsScalarTower.toAlgHom O R (D i)).mapMatrix (m := n)
    change aeval (g M) f = _
    change aeval M f = 0 at h
    rw [aeval_algHom_apply,h,map_zero]
  choose x hx hx' using he
  apply IsIntegral.tower_bot hi
  let y (j : Fin (Fintype.card n)) := fun i ↦ x i j
  rw [show algebraMap R (∀ i, D i) M.trace = ∑ j, y j from by
      funext i;rw [Finset.sum_apply];exact hx i]
  apply IsIntegral.sum
  intro j _
  refine ⟨f,hf,?_⟩
  change aeval (y j) f = 0
  funext i
  change Pi.evalAlgHom O D i (aeval (y j) f) = 0
  rw [← aeval_algHom_apply]
  exact hx' i j

theorem matrix_trace_integral [IsReduced R] {M : Matrix n n R}
    (hM : IsIntegral O M) : IsIntegral O M.trace := by
  let D (q : PrimeSpectrum R) := AlgebraicClosure q.asIdeal.ResidueField
  refine trace_integral_of_fields _ D ?_ hM
  rw [RingHom.injective_iff_ker_eq_bot]
  apply le_bot_iff.mp
  rw [← show nilradical R = ⊥ from nilradical_eq_zero R,nilradical_eq_sInf]
  intro x hx
  apply Ideal.mem_sInf.mpr
  intro q hq
  have : q.IsPrime := hq
  have h := congrFun (RingHom.mem_ker.mp hx) ⟨q,hq⟩
  apply Ideal.algebraMap_residueField_eq_zero.mp
  apply (algebraMap q.ResidueField (AlgebraicClosure q.ResidueField)).injective
  rw [map_zero]
  exact h

theorem trace_integral [IsReduced R] {S : Type} [CommRing S] [Algebra O S] [Algebra R S]
    [IsScalarTower O R S] (b : Module.Basis n R S) {x : S} (hx : IsIntegral O x) :
    IsIntegral O (Algebra.trace R S x) := by
  rw [Algebra.trace_eq_matrix_trace b]
  exact matrix_trace_integral (hx.map (Algebra.leftMulMatrix b))

end ScottishTwenty.Ordinary
end
