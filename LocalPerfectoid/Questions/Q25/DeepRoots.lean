module

public import LocalPerfectoid.Questions.Q25.StableFibre
import Mathlib.Algebra.Polynomial.Lifts

/-! # Root extraction for a stationary integral extension in characteristic p

If a monic polynomial has coefficients sufficiently deep in the
Frobenius image, its roots in a field lie in a prescribed Frobenius image.
The degree of the polynomial bounds the possible inseparability loss.
-/

@[expose] public section
noncomputable section

namespace ScottishTwentyFive.Eventual
open Polynomial Function TauCeti

variable (p : ℕ) [hp : Fact p.Prime]

theorem deep_root {L : Type} [Field L] [CharP L p] (P : L[X]) (hP : P.Monic)
    (x : L) (hx : P.eval x = 0) (m : ℕ)
    (h : ∀ i : ℕ, ∃ y : L, P.coeff i = y ^ (p ^ (P.natDegree + m))) :
    ∃ y : L, x = y ^ (p ^ m) := by
  let n := P.natDegree + m
  let M := (iterateFrobenius L p n).fieldRange
  have : CharP M p := (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
    apply (algebraMap M L).injective
    rw [map_natCast, CharP.cast_eq_zero L p, map_zero])
  have : IsPurelyInseparable M L := by
    rw [isPurelyInseparable_iff_pow_mem M p]
    intro t
    exact ⟨n, ⟨_, RingHom.mem_fieldRange.mpr ⟨t, rfl⟩⟩, rfl⟩
  have hLift : P ∈ lifts (algebraMap M L) := by
    rw [lifts_iff_coeff_lifts]
    intro i
    obtain ⟨y, hy⟩ := h i
    exact ⟨⟨_, RingHom.mem_fieldRange.mpr ⟨y, rfl⟩⟩, hy.symm⟩
  obtain ⟨q, hq⟩ := (mem_lifts _).mp hLift
  have hq' : q ≠ 0 := by
    intro e
    apply hP.ne_zero
    simp [← hq, e]
  have hd : q.natDegree = P.natDegree :=
    (natDegree_map_eq_of_injective (algebraMap M L).injective q).symm.trans
      (congrArg natDegree hq)
  have hdeg := natDegree_le_natDegree (minpoly.degree_le_of_ne_zero M x hq'
    (by rw [← eval_map_algebraMap, hq, hx]))
  obtain ⟨r, a, ha⟩ := IsPurelyInseparable.minpoly_eq_X_pow_sub_C M p x
  rw [ha, natDegree_sub_C, natDegree_X_pow, hd] at hdeg
  have hr : r ≤ P.natDegree := (Nat.lt_pow_self hp.out.one_lt).le.trans hdeg
  have hx' := minpoly.aeval M x
  rw [ha, map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at hx'
  obtain ⟨y, hy⟩ := RingHom.mem_fieldRange.mp a.property
  refine ⟨y ^ (p ^ (P.natDegree - r)), iterateFrobenius_inj L p r ?_⟩
  rw [iterateFrobenius_def, iterateFrobenius_def, hx', ← pow_mul, ← pow_mul, ← pow_add,
    ← pow_add, show P.natDegree - r + (m + r) = n by unfold n; omega]
  exact hy.symm

variable {D E : Type} [CommRing D] [CommRing E] (σ : D →+* D) (τ : E →+* E)

omit hp in
theorem deep_iterate (H : Surjective (fun x : Tower σ ↦ x ^ p)) (x : D) (r : ℕ) :
    ∃ (n : ℕ) (y : D), (σ ^ n) x = y ^ (p ^ r) := by
  induction r with
  | zero => exact ⟨0, x, by simp⟩
  | succ r ih =>
    obtain ⟨m, y, hy⟩ := ih
    obtain ⟨n, z, hz⟩ := (surjective_power_iff σ p).mp H y
    refine ⟨n + m, z, ?_⟩
    rw [pow_add]
    change (σ ^ n) ((σ ^ m) x) = _
    rw [hy, map_pow, hz, ← pow_mul, pow_succ']

omit hp in
theorem deep_coefficients (H : Surjective (fun x : Tower σ ↦ x ^ p)) (P : D[X]) (r : ℕ) :
    ∃ n : ℕ, ∀ i, ∃ y : D, (σ ^ n) (P.coeff i) = y ^ (p ^ r) := by
  choose m y hy using fun i ↦ deep_iterate p σ H (P.coeff i) r
  let n := (Finset.range (P.natDegree + 1)).sup m
  refine ⟨n, fun i ↦ ?_⟩
  by_cases hi : i ≤ P.natDegree
  · have hle : m i ≤ n := Finset.le_sup (f := m) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
    refine ⟨(σ ^ (n - m i)) (y i), ?_⟩
    rw [← map_pow, ← hy]
    change _ = ((σ ^ (n - m i)) * (σ ^ m i)) _
    rw [← pow_add, Nat.sub_add_cancel hle]
  · refine ⟨y (P.natDegree + 1), ?_⟩
    rw [← hy, coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hi),
      coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _), map_zero, map_zero]

end ScottishTwentyFive.Eventual
end
