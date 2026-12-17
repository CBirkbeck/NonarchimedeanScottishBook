module
public import LocalPerfectoid.Questions.Q20.TameFraction
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.Ring

/-! # The cyclotomic algebra over a ring with p invertible -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Cyclo
open Polynomial Finset
variable (p : ℕ) [hp : Fact p.Prime] (A : Type) [CommRing A]

abbrev Ext := AdjoinRoot (cyclotomic p A)
abbrev root := AdjoinRoot.root (cyclotomic p A)

omit hp in
theorem finite : Module.Finite A (Ext p A) :=
  (AdjoinRoot.powerBasis' (cyclotomic.monic p A)).finite

theorem injective [Nontrivial A] : Function.Injective (algebraMap A (Ext p A)) := by
  apply AdjoinRoot.of.injective_of_monic_of_degree_pos (cyclotomic.monic p A)
  rw [degree_cyclotomic]
  exact WithBot.coe_pos.mpr (Nat.totient_pos.mpr hp.out.pos)

theorem sum_zero : ∑ i ∈ range p, (root p A) ^ i = 0 := by
  have h : aeval (root p A) (cyclotomic p A) = 0 := AdjoinRoot.eval₂_root _
  have he := (congrArg (aeval (root p A)) (cyclotomic_prime A p)).symm.trans h
  simpa only [map_sum, map_pow, aeval_X] using he

theorem pow : (root p A) ^ p = 1 := by
  apply sub_eq_zero.mp
  rw [← geom_sum_mul, sum_zero, zero_mul]

theorem dvd : root p A - 1 ∣ (p : Ext p A) := by
  have he : (p : Ext p A) = ∑ i ∈ range p, (1 - (root p A) ^ i) := by
    rw [sum_sub_distrib, sum_zero, sub_zero, sum_const, card_range, nsmul_eq_mul, mul_one]
  rw [he]
  apply dvd_sum
  intro i _
  rw [← neg_sub (root p A ^ i) 1]
  exact dvd_neg.mpr ⟨∑ j ∈ range i, root p A ^ j, by rw [mul_comm, geom_sum_mul]⟩

variable {A} (hu : IsUnit (p : A))

include hu in
lemma unit_pow {n : ℕ} (hn : ¬ p ∣ n) : IsUnit (root p A ^ n - 1) := by
  obtain ⟨k, r, _, he⟩ := Tame.indices (Nat.pos_of_ne_zero (by
    intro h; exact hn (h ▸ dvd_zero _))) (hp.out.coprime_iff_not_dvd.mpr hn).symm
  have h : IsUnit (root p A - 1) := isUnit_of_dvd_unit (dvd p A) (by
    rw [← map_natCast (algebraMap A (Ext p A))]
    exact hu.map _)
  apply isUnit_of_dvd_unit _ h
  refine ⟨∑ j ∈ range r, (root p A ^ n) ^ j, ?_⟩
  rw [mul_comm, geom_sum_mul, ← pow_mul, he, pow_add, pow_one, mul_comm k, pow_mul, pow, one_pow,
    mul_one]

include hu in
theorem sum_pow (n : ℕ) : (∑ i ∈ range p, (root p A ^ n) ^ i) =
    if p ∣ n then (p : Ext p A) else 0 := by
  split
  · rename_i hn
    obtain ⟨m, rfl⟩ := hn
    simp [pow_mul, pow]
  · rename_i hn
    apply (unit_pow p hu hn).mul_left_inj.mp
    rw [geom_sum_mul, ← pow_mul, mul_comm n, pow_mul, pow, one_pow, sub_self, zero_mul]

end ScottishTwenty.Cyclo
end
