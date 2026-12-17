module

public import LocalPerfectoid.Questions.Q09.Branch
public import Mathlib.Algebra.Polynomial.Derivative
public import TauCeti.RingTheory.Huber.Uniform

/-!
# Cutting a simple root by the unit disc

Let P have power-bounded coefficients including a one, and b be a root
with P'(b) invertible. Clearing the denominators of Q/P'(b), where
P=(X-b)Q, gives an integral polynomial E evaluating to a fixed power
of a pseudouniformizer. If x^n=h(b) with h integral, then
x^n E ≡ h E mod P. Apply a single integral projection D killing this
multiple of P. Both D(E) and x^n D(E) are integral, so x D(E) is
integral coefficientwise. At b this is the required bounded multiple
of x. This uses neither a spectral formula nor a splitting field.
-/

@[expose] public section
noncomputable section
namespace ScottishNine.Branch
open Polynomial TauCeti TauCeti.Huber Filter Topology

variable {A : Type*} [CommRing A] {k : ℕ}

theorem integral_project (R : Subring A) (P : Polynomial R) (N : ℕ)
    (w : Fin (k + 1) → R) (H : A[X]) (hH : ∀ i, H.coeff i ∈ R) (i : ℕ) :
    (project P N w R.subtype H).coeff i ∈ R := by
  obtain ⟨h, rfl⟩ := (mem_lifts H (f := R.subtype)).mp ((lifts_iff_coeff_lifts H).mpr
    (fun j ↦ ⟨⟨_, hH j⟩, rfl⟩))
  have hmap := project_map P N w (RingHom.id R) R.subtype h
  rw [RingHom.comp_id] at hmap
  rw [← hmap, coeff_map]
  exact Subtype.property _

theorem integral_mul (R : Subring A) {f g : A[X]} (hf : ∀ i, f.coeff i ∈ R)
    (hg : ∀ i, g.coeff i ∈ R) (i : ℕ) : (f * g).coeff i ∈ R := by
  rw [coeff_mul]
  exact R.sum_mem (fun _ _ ↦ R.mul_mem (hf _) (hg _))

/-- A root-closed coefficient ring gives the same bound for all powers. -/
theorem root_bound (R : Subring A)
    (hR : ∀ (a : A) (n : ℕ), 0 < n → a ^ n ∈ R → a ∈ R)
    (P : Polynomial R) (hk : P.coeff k = 1) (b : A) (Q : A[X])
    (hQ : P.map R.subtype = (X - C b) * Q)
    (c : A) (hc : ∀ i, (C c * Q).coeff i ∈ R)
    (x : A) {n : ℕ} (hn : 0 < n) (f : A[X]) (hf : ∀ i, f.coeff i ∈ R)
    (he : f.eval b = x ^ n) :
    ∃ g : A[X], (∀ i, g.coeff i ∈ R) ∧ g.eval b = (c * Q.eval b) * x := by
  obtain ⟨q, hq⟩ := X_sub_C_dvd_sub_C_eval (a := b) (p := f)
  rw [he] at hq
  let E := C c * Q
  let N := (C c * q).natDegree + 1
  have hdeg : (C c * q).degree < N :=
    degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _))
  obtain ⟨w, hw⟩ := weights P N hk
  let D := project P N w R.subtype
  have hsub : (x ^ n) • E = f * E - P.map R.subtype * (C c * q) := by
    rw [smul_eq_C_mul, hQ]
    unfold E
    linear_combination -C c * Q * hq
  have hproj : x ^ n • D E = D (f * E) := by
    rw [← map_smul, hsub]
    exact project_sub_mul P w hw _ _ _ hdeg
  refine ⟨x • D E, ?_, ?_⟩
  · intro i
    have hu : (D E).coeff i ∈ R := integral_project R P N w E hc i
    have hv : (x ^ n • D E).coeff i ∈ R := by
      rw [hproj]
      exact integral_project R P N w _ (integral_mul R hf hc) i
    rw [smul_eq_C_mul, coeff_C_mul] at hv ⊢
    apply hR _ n hn
    rw [mul_pow, show (D E).coeff i ^ n = (D E).coeff i * (D E).coeff i ^ (n - 1) by
      rw [← pow_succ', Nat.sub_add_cancel hn], ← mul_assoc]
    exact R.mul_mem hv (R.pow_mem hu _)
  · rw [eval_smul, smul_eq_mul]
    unfold D E
    rw [project_apply, hQ]
    simp [eval_sub, eval_mul, mul_comm]

variable [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A]
    {π : A}

/-- A single scalar makes all the coefficients power bounded. -/
theorem clear (hπ : IsPseudoUniformizer π) (Q : A[X]) :
    ∃ m : ℕ, ∀ i, IsPowerBounded ((C (π ^ m) * Q).coeff i) := by
  have ht : Tendsto (fun n : ℕ ↦ π ^ n) atTop (𝓝 0) := hπ.isTopologicallyNilpotent
  have he : ∀ᶠ m in atTop, ∀ i ∈ Q.support, π ^ m * Q.coeff i ∈ powerBoundedSubring A := by
    refine (Finset.eventually_all _).mpr fun i _ ↦ ?_
    have h := ht.mul_const (Q.coeff i)
    rw [zero_mul] at h
    exact h.eventually ((isOpen_powerBoundedSubring A).mem_nhds (Subring.zero_mem _))
  obtain ⟨m, hm⟩ := he.exists
  refine ⟨m, fun i ↦ mem_powerBoundedSubring.mp ?_⟩
  rw [coeff_C_mul]
  by_cases hi : i ∈ Q.support
  · exact hm _ hi
  rw [notMem_support_iff.mp hi, mul_zero]
  exact Subring.zero_mem _

/-- The denominator depends only on the primitive relation and the chosen
simple root. Neither the element nor its exponent affects the bound. -/
theorem simple_root_bound (hπ : IsPseudoUniformizer π)
    (P : A[X]) (hP : ∀ i, IsPowerBounded (P.coeff i)) (hk : P.coeff k = 1)
    (b : A) (hb : P.eval b = 0) (hd : IsUnit (P.derivative.eval b)) :
    ∃ m : ℕ, ∀ (x : A) (n : ℕ), 0 < n → ∀ f : A[X],
      (∀ i, IsPowerBounded (f.coeff i)) → f.eval b = x ^ n →
      ∃ g : A[X], (∀ i, IsPowerBounded (g.coeff i)) ∧ g.eval b = π ^ m * x := by
  let R := powerBoundedSubring A
  obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.mpr (show P.IsRoot b from hb)
  have hu : IsUnit (Q.eval b) := by
    rw [hQ, derivative_mul] at hd
    simpa [eval_add, eval_mul, eval_sub] using hd
  obtain ⟨z, hz⟩ := hu.exists_left_inv
  obtain ⟨m, hm⟩ := clear hπ (C z * Q)
  rw [← mul_assoc, ← C_mul] at hm
  obtain ⟨P₀, h₀⟩ := (mem_lifts P (f := R.subtype)).mp ((lifts_iff_coeff_lifts P).mpr
    (fun j ↦ ⟨⟨_, mem_powerBoundedSubring.mpr (hP j)⟩, rfl⟩))
  have hk₀ : P₀.coeff k = 1 := by
    rw [← h₀, coeff_map] at hk
    exact Subtype.ext hk
  have hR (a : A) (n : ℕ) (hn : 0 < n) (ha : a ^ n ∈ R) : a ∈ R :=
    mem_powerBoundedSubring.mpr (IsPowerBounded.of_pow hn.ne' (mem_powerBoundedSubring.mp ha))
  refine ⟨m, ?_⟩
  intro x n hn f hf he
  obtain ⟨g, hg, hg'⟩ := root_bound R hR P₀ hk₀ b Q (h₀.trans hQ)
    (π ^ m * z) (fun i ↦ mem_powerBoundedSubring.mpr (hm i)) x hn f
    (fun i ↦ mem_powerBoundedSubring.mpr (hf i)) he
  rw [mul_assoc (π ^ m) z, hz, mul_one] at hg'
  exact ⟨g, fun i ↦ mem_powerBoundedSubring.mp (hg i), hg'⟩

end ScottishNine.Branch
end
