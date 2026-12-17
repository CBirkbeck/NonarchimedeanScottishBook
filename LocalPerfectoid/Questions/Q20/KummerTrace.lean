module
public import LocalPerfectoid.Questions.Q20.Kummer
public import Mathlib.RingTheory.Trace.Basic
public import TauCeti.RingTheory.IntegralClosure.Quotient
public import TauCeti.LinearAlgebra.Matrix.Trace.IsIntegral
import Mathlib.Tactic.Ring

/-! # Explicit almost trace surjectivity in a Kummer tower

The trace weight works in the full monic algebra, including when the
polynomial already splits. No separability, domain or almost-purity
theorem is used in the trace calculation.
-/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Kummer

open Algebra Polynomial Finset

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (b : PowerBasis A B) {u : A} {p : ℕ} (hd : b.dim = p)
    (hu : b.gen ^ p = algebraMap A B u)

include hd hu in
theorem trace_pow_zero {r : ℕ} (hr : 0 < r) (hrp : r < p) :
    trace A B (b.gen ^ r) = 0 := by
  rw [trace_eq_matrix_trace b.basis, Matrix.trace]
  apply sum_eq_zero
  intro i _
  rw [Matrix.diag_apply, leftMulMatrix_apply, LinearMap.toMatrix_apply]
  change b.basis.repr (b.gen ^ r * b.basis i) i = 0
  rw [b.basis_eq_pow, ← pow_add]
  have hi : i.val < p := hd ▸ i.isLt
  by_cases h : r + i.val < p
  · let j : Fin b.dim := ⟨r + i.val, hd.symm ▸ h⟩
    have hj : j ≠ i := fun e ↦ by
      have : r + i.val = i.val := congrArg Fin.val e
      omega
    rw [show b.gen ^ (r + i.val) = b.basis j from (b.basis_eq_pow j).symm,
      b.basis.repr_self_apply, ite_eq_right hj]
  let j : Fin b.dim := ⟨r + i.val - p, by omega⟩
  have hj : j ≠ i := fun e ↦ by
    have : r + i.val - p = i.val := congrArg Fin.val e
    omega
  have he : b.gen ^ (r + i.val) = u • b.basis j := by
    rw [b.basis_eq_pow, Algebra.smul_def, ← hu, ← pow_add]
    congr 1
    change _ = p + (r + i.val - p)
    omega
  rw [he, map_smul, Finsupp.smul_apply, b.basis.repr_self_apply, ite_eq_right hj, smul_zero]

include hd in
theorem trace_scalar (a : A) : trace A B (algebraMap A B a) = (p : A) * a := by
  rw [trace_eq_matrix_trace b.basis, Matrix.trace]
  have h (i : Fin b.dim) :
      (leftMulMatrix b.basis (algebraMap A B a)) i i = a := by
    rw [leftMulMatrix_apply, LinearMap.toMatrix_apply]
    change b.basis.repr (algebraMap A B a * b.basis i) i = a
    rw [← Algebra.smul_def, map_smul, Finsupp.smul_apply, b.basis.repr_self_apply, ite_eq_left rfl,
      smul_eq_mul, mul_one]
  simp only [Matrix.diag_apply, h, sum_const, card_univ, Fintype.card_fin, hd, nsmul_eq_mul]

include hd hu in
theorem trace_shift (hp : 0 < p) (a : A) :
    trace A B ((b.gen - algebraMap A B a) ^ (p - 1) * b.gen) = (p : A) * u := by
  rw [sub_eq_add_neg, ← map_neg, add_pow, sum_mul, map_sum, sum_eq_single (p - 1)]
  · rw [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, mul_one, ← pow_succ,
      Nat.sub_add_cancel hp, hu, trace_scalar b hd]
  · intro i hi hi'
    have hlt := mem_range.mp hi
    have he : b.gen ^ i * algebraMap A B (-a) ^ (p - 1 - i) * (↑((p - 1).choose i) : B) * b.gen =
        ((-a) ^ (p - 1 - i) * ((p - 1).choose i : A)) • b.gen ^ (i + 1) := by
      rw [Algebra.smul_def, map_mul, map_pow, map_natCast, pow_succ]
      ring
    rw [he, map_smul, trace_pow_zero b hd hu (Nat.succ_pos _) (by omega), smul_zero]
  · simp

namespace Data

variable {S : Type*} [CommRing S] (D : Data p S) (hp : p.Prime)
    (ψ : S →+* A) (s : Sˣ) (hA : IsUnit (p : A))

include hp hd hA in
theorem trace_element (hs : b.gen ^ p = algebraMap A B (ψ s.val))
    (m : ℕ) (hm : 0 < m) :
    ∃ v ∈ D.lattice ((algebraMap A B).comp ψ) s b.gen,
      trace A B v = ψ (D.t m) := by
  let φ := (algebraMap A B).comp ψ
  let T := D.lattice φ s b.gen
  have hB : IsUnit (p : B) := by rw [← map_natCast (algebraMap A B)]; exact hA.map _
  obtain ⟨a, z, hz, ha⟩ := D.coordinate_exists hp φ s b.gen hB m hm
  let w := (D.e * s)
  let v := z ^ (p - 1) * b.gen * φ (w⁻¹).val
  have hv : v ∈ T := T.mul_mem (T.mul_mem (T.pow_mem hz _) (D.mem_root hp φ s b.gen hB))
    (D.baseMap φ s b.gen _).property
  refine ⟨v, hv, ?_⟩
  let L := scale D.t m
  have he : ψ (L ^ (p - 1) * w.val) • v =
      (b.gen - algebraMap A B (ψ a)) ^ (p - 1) * b.gen := by
    rw [Algebra.smul_def]
    change φ _ * _ = (b.gen - φ a) ^ (p - 1) * b.gen
    rw [sub_eq_iff_eq_add'.mpr ha, map_mul, map_pow, mul_pow]
    unfold v
    have hw : φ w.val * φ (w⁻¹).val = 1 := by rw [← map_mul, w.mul_inv, map_one]
    linear_combination (φ L ^ (p - 1) * z ^ (p - 1) * b.gen) * hw
  have ht := congrArg (trace A B) he
  rw [map_smul, smul_eq_mul, trace_shift b hd hs hp.pos] at ht
  apply ((D.unit_scale hp ψ hA m).pow (p - 1) |>.mul (w.isUnit.map ψ)).mul_left_cancel
  rw [map_mul, map_pow] at ht
  rw [ht]
  have h : (p : S) * s.val = L ^ (p - 1) * w.val * D.t m := by
    rw [D.relation hp m]
    change D.e.val * (L ^ (p - 1) * D.t m) * s.val = L ^ (p - 1) * (D.e.val * s.val) * D.t m
    ring
  simpa only [map_mul, map_natCast, map_pow] using congrArg ψ h

include hp hd hA in
/-- An actual trace-one element at the cost of one arbitrarily small root. -/
theorem trace_one (hs : b.gen ^ p = algebraMap A B (ψ s.val))
    (m : ℕ) (hm : 0 < m) :
    ∃ v : B, trace A B v = 1 ∧
      ψ (D.t m) • v ∈ D.lattice ((algebraMap A B).comp ψ) s b.gen := by
  have ht : IsUnit (ψ (D.t m)) := by
    have h := congrArg ψ (D.relation hp m)
    rw [map_natCast, map_mul, map_mul] at h
    rw [h] at hA
    exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_right hA)
  obtain ⟨v, hv, he⟩ := D.trace_element b hd hp ψ s hA hs m hm
  refine ⟨(ht.unit⁻¹).val • v, ?_, ?_⟩
  · rw [map_smul, he, smul_eq_mul, mul_comm, ht.mul_val_inv]
  · rwa [smul_smul, ht.mul_val_inv, one_smul]

abbrev full (p : ℕ) (ψ : S →+* A) (s : Sˣ) := AdjoinRoot (X ^ p - C (ψ s.val))

abbrev generator (p : ℕ) (ψ : S →+* A) (s : Sˣ) : full p ψ s :=
  AdjoinRoot.root (X ^ p - C (ψ s.val))

theorem generator_pow :
    generator p ψ s ^ p = algebraMap A (full p ψ s) (ψ s.val) := by
  have h := AdjoinRoot.mk_self (f := X ^ p - C (ψ s.val))
  rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at h
  exact sub_eq_zero.mp h

include hp hA in
/-- The full Kummer step, whether or not the original unit had a p-th root. -/
theorem adjoin_trace_one [Nontrivial A] (m : ℕ) (hm : 0 < m) :
    ∃ v : full p ψ s, trace A (full p ψ s) v = 1 ∧
      ψ (D.t m) • v ∈ D.lattice ((algebraMap A (full p ψ s)).comp ψ) s (generator p ψ s) := by
  let b := AdjoinRoot.powerBasis' (monic_X_pow_sub_C (ψ s.val) hp.ne_zero)
  exact D.trace_one b (natDegree_X_pow_sub_C _) hp ψ s hA (generator_pow ψ s) m hm

end Data

variable {S : Type*} [CommRing S]

theorem matrix_integral [Algebra S A] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι A} (hM : IsIntegral S M) : IsIntegral S M.trace := by
  apply TauCeti.isIntegral_of_forall_isMinimalPrime
  intro J hJ
  have := hJ.isPrime
  let K := FractionRing (A ⧸ J)
  let m := (IsScalarTower.toAlgHom S (A ⧸ J) K).comp (Ideal.Quotient.mkₐ S J)
  have h : IsIntegral S (M.map m) := hM.map (m.mapMatrix (m := ι))
  have h' := Matrix.isIntegral_trace h
  rw [← AddMonoidHom.map_trace] at h'
  exact (isIntegral_algebraMap_iff (B := K)).mp h'

/-- Regular trace of an integral element of a finite free commutative algebra
over an arbitrary commutative base, with respect to a third scalar ring. -/
theorem trace_integral {ι : Type*} [Fintype ι] (b : Module.Basis ι A B) (ψ : S →+* A)
    {z : B} (hz : ((algebraMap A B).comp ψ).IsIntegralElem z) :
    ψ.IsIntegralElem (trace A B z) := by
  classical
  let := ψ.toAlgebra
  let := ((algebraMap A B).comp ψ).toAlgebra
  have : IsScalarTower S A B := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  rw [trace_eq_matrix_trace b]
  exact matrix_integral (S := S) ((show IsIntegral S z from hz).map
    ((leftMulMatrix b).restrictScalars S))

namespace Data

variable (D : Data p S) (hp : p.Prime) (ψ : S →+* A) (s : Sˣ) (hA : IsUnit (p : A))

include hp hA in
/-- Bounded retraction for a single Kummer step. The trace sends the
entire integral closure upstairs back into the downstairs integral
closure after paying the single prescribed root tₘ. -/
theorem adjoin_retract [Nontrivial A] (m : ℕ) (hm : 0 < m) :
    ∃ T : full p ψ s →ₗ[A] A, (∀ x, T (algebraMap A _ x) = x) ∧
      ∀ z, ((algebraMap A (full p ψ s)).comp ψ).IsIntegralElem z →
        ψ.IsIntegralElem (ψ (D.t m) * T z) := by
  let B := full p ψ s
  let φ := (algebraMap A B).comp ψ
  let X := generator p ψ s
  obtain ⟨v, hv, ht⟩ := D.adjoin_trace_one hp ψ s hA m hm
  let T := (trace A B).comp (Algebra.lmul A B v)
  refine ⟨T, fun x ↦ ?_, fun z hz ↦ ?_⟩
  · change trace A B (v * algebraMap A B x) = x
    rw [mul_comm, ← Algebra.smul_def, map_smul, hv, smul_eq_mul, mul_one]
  have hB : IsUnit (p : B) := by rw [← map_natCast (algebraMap A B)]; exact hA.map _
  have w : φ.IsIntegralElem (ψ (D.t m) • v) :=
    (D.integral hp φ s X hB (generator_pow ψ s) ⟨_, ht⟩).map (D.lattice φ s X).subtype
  change ψ.IsIntegralElem (ψ (D.t m) * trace A B (v * z))
  rw [← smul_eq_mul, ← map_smul, ← smul_mul_assoc]
  exact trace_integral (AdjoinRoot.powerBasis' (monic_X_pow_sub_C (ψ s.val) hp.ne_zero)).basis
    ψ (w.mul φ hz)

end Data
end ScottishTwenty.Kummer
end
