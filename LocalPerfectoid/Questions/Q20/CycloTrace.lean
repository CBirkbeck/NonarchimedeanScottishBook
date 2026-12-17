module
public import LocalPerfectoid.Questions.Q20.CycloBase
public import LocalPerfectoid.Questions.Q20.SwanAscent

/-! # Trace duality in the prime cyclotomic algebra -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Cyclo
open Polynomial Finset

variable (p : ℕ) [hp : Fact p.Prime] {A : Type} [CommRing A] (hu : IsUnit (p : A))

def twist (hu : IsUnit (p : A)) (i : Fin (p - 1)) : Ext p A →ₐ[A] Ext p A :=
  AdjoinRoot.liftAlgHom (cyclotomic p A) (Algebra.ofId A (Ext p A)) (root p A ^ (i.val + 1)) (by
    change aeval (root p A ^ (i.val + 1)) (cyclotomic p A) = 0
    have he := congrArg (aeval (root p A ^ (i.val + 1))) (cyclotomic_prime A p)
    rw [he, map_sum]
    simp only [map_pow, aeval_X]
    exact (sum_pow p hu _).trans
      (ite_eq_right (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) (by omega))))

theorem twist_root (i : Fin (p - 1)) :
    twist p hu i (root p A) = root p A ^ (i.val + 1) :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

theorem twist_one : twist p hu ⟨0, Nat.sub_pos_of_lt hp.out.one_lt⟩ = AlgHom.id A _ := by
  apply AdjoinRoot.algHom_ext
  change twist p hu _ (root p A) = root p A
  rw [twist_root, pow_one]

lemma moment (n : ℕ) :
    (∑ i, twist p hu i (root p A ^ n)) = algebraMap A (Ext p A)
      ((if p ∣ n then (p : A) else 0) - 1) := by
  have hh : (∑ i : Fin (p - 1), (root p A ^ n) ^ (i.val + 1)) + 1 =
      ∑ i ∈ range p, (root p A ^ n) ^ i := by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ (root p A ^ n) ^ (i + 1)),
      ← pow_zero (root p A ^ n), ← sum_range_succ', Nat.sub_add_cancel hp.out.pos]
  have he (i : Fin (p - 1)) : twist p hu i (root p A ^ n) = (root p A ^ n) ^ (i.val + 1) := by
    rw [map_pow, twist_root, ← pow_mul, Nat.mul_comm, pow_mul]
  simp only [he]
  rw [map_sub, map_one, eq_sub_iff_add_eq, hh, sum_pow p hu]
  split <;> simp

lemma scalar (x : Ext p A) : ∃ a, (∑ i, twist p hu i x) = algebraMap A (Ext p A) a := by
  induction x using AdjoinRoot.induction_on with
  | ih f =>
    rw [← AdjoinRoot.aeval_eq]
    change ∃ a, (∑ i, twist p hu i (aeval (root p A) f)) = algebraMap A (Ext p A) a
    induction f using Polynomial.induction_on' with
    | add f h hf hh =>
      obtain ⟨a, ha⟩ := hf
      obtain ⟨b, hb⟩ := hh
      exact ⟨a + b, by simp only [map_add, sum_add_distrib, ha, hb]⟩
    | monomial n a =>
      refine ⟨a * ((if p ∣ n then (p : A) else 0) - 1), ?_⟩
      simp only [← C_mul_X_pow_eq_monomial, map_mul, aeval_C, map_pow, aeval_X,
        AlgHom.commutes, ← mul_sum]
      rw [← moment p hu n]
      simp only [map_pow]

include hu in
theorem swan [Nontrivial A] (hs : SwanSeminormal A) : SwanSeminormal (Ext p A) := by
  let := finite p A
  have : Algebra.IsIntegral A (Ext p A) := Algebra.IsIntegral.of_finite _ _
  let e : Fin (p - 1) := ⟨0, Nat.sub_pos_of_lt hp.out.one_lt⟩
  let ζ := root p A
  obtain ⟨w, hw⟩ := (hu.map (algebraMap A (Ext p A))).exists_right_inv
  rw [map_natCast] at hw
  apply SwanAscent.swan hs (injective p A) (twist p hu) e
    (by intro x; unfold e; rw [twist_one]; rfl) (scalar p hu)
    (fun j : Fin p ↦ w * (ζ ^ (p - 1)) ^ j.val) (fun j ↦ ζ ^ j.val)
  intro i
  have he (j : Fin p) :
      w * (ζ ^ (p - 1)) ^ j.val * twist p hu i (ζ ^ j.val) = w * (ζ ^ i.val) ^ j.val := by
    unfold ζ
    rw [map_pow, twist_root, mul_assoc, ← mul_pow, ← pow_add,
      show p - 1 + (i.val + 1) = p + i.val by omega, pow_add, pow, one_mul]
  simp only [he]
  rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun k ↦ (ζ ^ i.val) ^ k)]
  unfold ζ
  rw [sum_pow p hu]
  by_cases h : i = e
  · subst i
    simp only [e, Nat.dvd_zero, ite_true]
    exact (mul_comm ..).trans hw
  have hi : 0 < i.val := Nat.pos_of_ne_zero (fun he ↦ h (Fin.ext he))
  rw [ite_eq_right (Nat.not_dvd_of_pos_of_lt hi (by omega : i.val < p)), mul_zero,
    ite_eq_right h]

end ScottishTwenty.Cyclo
end
