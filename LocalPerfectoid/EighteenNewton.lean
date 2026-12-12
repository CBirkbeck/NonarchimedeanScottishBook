module

public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.RingTheory.AdjoinRoot

@[expose] public section

namespace ScottishEighteen
open Polynomial
noncomputable section

variable {A C : Type*} [CommRing A] [CommRing C] [Algebra A C]

/-- The degree p auxiliary polynomial. -/
def testPoly (p : ℕ) (π a : A) : A[X] :=
  X^p - (Polynomial.C (π^(2*p)) * X + Polynomial.C a)

abbrev testRing (p : ℕ) (π a : A) := AdjoinRoot (testPoly p π a)

variable {p : ℕ} {π a : A}

theorem test_relation (p : ℕ) (π a : A) :
    let z := AdjoinRoot.root (testPoly p π a)
    z ^ p = algebraMap A _ (π^(2*p)) * z + algebraMap A _ a := by
  have h := AdjoinRoot.eval₂_root (testPoly p π a)
  unfold testPoly at h
  rw [eval₂_sub,eval₂_pow,eval₂_X,eval₂_add,eval₂_mul,eval₂_C,eval₂_X,
    eval₂_C,sub_eq_zero] at h
  exact h

private theorem trace_diagonal {l : A} {z : C} (e : Module.Basis (Fin p) A C)
    (he : ∀ i, e i = z ^ (i : ℕ)) (hz : z^p = algebraMap A _ l * z + algebraMap A _ a)
    {k : ℕ} (hk : k < p) (i : Fin p) :
    (Algebra.leftMulMatrix e (z^k)) i i =
      if k = 0 then 1 else if k = p - 1 ∧ (i:ℕ) ≠ 0 then l else 0 := by
  rw [Algebra.leftMulMatrix_eq_repr_mul, he, ← pow_add]
  by_cases h : k + i.val < p
  · let j : Fin p := ⟨k+i.val,h⟩
    rw [← show e j = z ^ (k+i.val) from he j,e.repr_self_apply]
    have hj : j = i ↔ k = 0 := by simp [Fin.ext_iff,j]
    by_cases hk0 : k = 0
    · simp [hj,hk0]
    · simp [hj,hk0,show ¬ (k = p-1 ∧ i.val ≠ 0) by omega]
  · let j : Fin p := ⟨k+i.val-p+1,by omega⟩
    let r : Fin p := ⟨k+i.val-p,by omega⟩
    have heq : z^(k+i.val) = l • (e j) + a • (e r) := by
      rw [he,he,Algebra.smul_def,Algebra.smul_def]
      change _ = _ * z^(k+i.val-p+1) + _ * z^(k+i.val-p)
      conv_lhs => rw [show k+i.val = p+(k+i.val-p) by omega, pow_add,hz]
      rw [pow_succ',add_mul,mul_assoc]
    have hj : j = i ↔ k = p - 1 := by rw [Fin.ext_iff]; change k+i.val-p+1 = _ ↔ _;omega
    have hr : r ≠ i := by rw [Ne,Fin.ext_iff]; change ¬ k+i.val-p = _;omega
    rw [heq,map_add,map_smul,map_smul,Finsupp.add_apply,Finsupp.smul_apply,Finsupp.smul_apply,
      e.repr_self_apply,e.repr_self_apply]
    simp [hj,hr,show k ≠ 0 by omega,show i.val ≠ 0 by omega,mul_ite]

private theorem trace_low_degree {l : A} {z : C} (e : Module.Basis (Fin p) A C)
    (he : ∀ i, e i = z ^ (i:ℕ)) (hz : z^p = algebraMap A _ l * z + algebraMap A _ a)
    (hp : 1 < p) {k : ℕ} (hk : k < p) :
    Algebra.trace A C (z^k) =
      if k = 0 then (p:A) else if k = p - 1 then (p-1:A)*l else 0 := by
  rw [Algebra.trace_eq_matrix_trace e, Matrix.trace]
  simp only [Matrix.diag_apply,trace_diagonal e he hz hk]
  by_cases hk0 : k = 0
  · simp [hk0]
  by_cases hkp : k = p - 1
  · simp only [hkp,true_and,ite_false,ite_true,show p-1 ≠ 0 by omega]
    let t : Fin p := ⟨0,by omega⟩
    have h (i : Fin p) : (if i.val ≠ 0 then l else 0) = l - if i = t then l else 0 := by
      by_cases hi : i.val = 0 <;> simp [Fin.ext_iff,t,hi]
    simp_rw [h]
    rw [Finset.sum_sub_distrib, Finset.sum_const]
    simp [nsmul_eq_mul,sub_mul]
  · simp [hk0,hkp]

private theorem trace_shift_basis {l : A} {z : C} (e : Module.Basis (Fin p) A C)
    (he : ∀ i, e i = z ^ (i:ℕ)) (hz : z^p = algebraMap A _ l * z + algebraMap A _ a)
    (hp : 1 < p) (b : A) :
    Algebra.trace A C ((z - algebraMap A C b)^(p-1)) =
      (p-1:A)*l + p*(-b)^(p-1) := by
  rw [sub_eq_add_neg,← map_neg,add_pow,map_sum,Finset.sum_range_succ]
  have hm (k : ℕ) (hk : k < p-1) :
      Algebra.trace A C (z^k * algebraMap A C (-b)^(p-1-k) * ↑((p-1).choose k)) =
      if k = 0 then (p:A)*(-b)^(p-1) else 0 := by
    rw [← map_pow, ← map_natCast (algebraMap A C), mul_assoc, ← map_mul, mul_comm,
      ← Algebra.smul_def, map_smul, trace_low_degree e he hz hp (by omega), smul_eq_mul]
    by_cases hk0 : k = 0
    · simp [hk0,mul_comm]
    · simp [hk0,show k ≠ p-1 by omega]
  rw [Finset.sum_congr (s₂ := Finset.range (p-1)) rfl
    (fun k hk ↦ hm k (Finset.mem_range.mp hk)),Finset.sum_ite_eq']
  simp only [Nat.choose_self, Nat.sub_self,pow_zero,Nat.cast_one,mul_one]
  rw [trace_low_degree e he hz hp (by omega)]
  simp [show p-1 ≠ 0 by omega,show 0 < p-1 by omega,add_comm]

theorem test_degree_bound (hp : 1 < p) (π a : A) :
    (Polynomial.C (π^(2*p)) * X + Polynomial.C a).degree < ↑p := by
  refine (degree_add_le ..).trans_lt ((max_le (degree_C_mul_X_le _)
    (degree_C_le.trans zero_le_one)).trans_lt ?_)
  exact_mod_cast hp

theorem test_monic (hp : 1 < p) (π a : A) : (testPoly p π a).Monic :=
  monic_X_pow_sub (test_degree_bound hp π a)

theorem test_degree [Nontrivial A] (hp : 1 < p) (π a : A) :
    (testPoly p π a).natDegree = p := by
  apply natDegree_eq_of_degree_eq_some
  rw [testPoly,degree_sub_eq_left_of_degree_lt,degree_X_pow]
  rw [degree_X_pow]
  exact test_degree_bound hp π a

instance test_finite [h : Fact p.Prime] : Module.Finite A (testRing p π a) :=
  Module.Finite.of_basis (AdjoinRoot.powerBasis' (test_monic h.out.one_lt π a)).basis

instance test_free [h : Fact p.Prime] : Module.Free A (testRing p π a) :=
  Module.Free.of_basis (AdjoinRoot.powerBasis' (test_monic h.out.one_lt π a)).basis

/-- Newton sum for the shifted auxiliary root, in arbitrary characteristic. -/
theorem trace_shift (hp : 1 < p) (π a b : A) :
    let z := AdjoinRoot.root (testPoly p π a)
    Algebra.trace A (testRing p π a) ((z - algebraMap A _ b)^(p-1)) =
      (p-1:A)*π^(2*p) + p*(-b)^(p-1) := by
  rcases subsingleton_or_nontrivial A with h|h
  · exact Subsingleton.elim _ _
  let P := AdjoinRoot.powerBasis' (test_monic hp π a)
  have hdim : P.dim = p := (AdjoinRoot.powerBasis'_dim _).trans (test_degree hp π a)
  refine trace_shift_basis (P.basis.reindex (finCongr hdim)) ?_
    (test_relation p π a) hp b
  intro i
  rw [Module.Basis.reindex_apply,P.basis_eq_pow,show P.gen = _ from AdjoinRoot.powerBasis'_gen _]
  rfl

end
end ScottishEighteen
