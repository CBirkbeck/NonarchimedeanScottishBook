module
public import LocalPerfectoid.Questions.Q20.TameSum
import Mathlib.Tactic.Ring

/-! # Tame cyclic decompositions at the branch locus -/

@[expose] public section
namespace ScottishTwenty.Tame
open TauCeti.Perfectoid Finset

variable {p m : ℕ} [hp : Fact p.Prime] {S T : Type} [CommRing S] [CommRing T]

include hp in
lemma unit_order [IsIntegralPerfectoid p S] (hm : 0 < m) (hc : m.Coprime p) : IsUnit (m : S) := by
  obtain ⟨k, r, _, he⟩ := indices hm hc
  have hh : IsUnit ((m : S) * r) := by
    apply Ideal.isUnit_of_sub_one_mem_jacobson
    rw [← Nat.cast_mul, he, Nat.cast_add, Nat.cast_one, Nat.cast_mul, add_sub_cancel_left]
    exact IsAdicComplete.le_jacobson (Ideal.span {(p : S)})
      (Ideal.mem_span_singleton.mpr (dvd_mul_left _ _))
  exact isUnit_of_mul_isUnit_left hh

variable [Algebra S T] (g : T →ₐ[S] T) (hg : ∀ z, g^[m] z = z)

def part (x : T) (a : S) (m : ℕ) : T :=
  ∑ i ∈ range m, algebraMap S T a ^ i * g^[i] x

include hg in
lemma invariant (x : T) (a : S) (ha : a ^ m = 1) :
    g ((part g x a m) ^ m) = (part g x a m) ^ m := by
  let F (i : ℕ) := algebraMap S T a ^ i * g^[i] x
  have hfm : F m = F 0 := by simp [F, hg, ← map_pow, ha]
  have he : algebraMap S T a * g (part g x a m) = part g x a m := by
    unfold part
    rw [map_sum, mul_sum]
    change _ = ∑ i ∈ range m, F i
    calc
      _ = ∑ i ∈ range m, F (i + 1) := by
        apply sum_congr rfl
        intro i _
        rw [map_mul, map_pow, AlgHom.commutes, ← mul_assoc, ← pow_succ']
        simp only [F, Function.iterate_succ_apply']
      _ = _ := by
        apply add_right_cancel (b := F 0)
        exact (sum_range_succ' F m).symm.trans (by rw [sum_range_succ, hfm])
  have hh := congrArg (fun z : T ↦ z ^ m) he
  simpa only [mul_pow, ← map_pow, ha, map_one, one_mul] using hh

include hg in
lemma decompose (hm : 0 < m) (hu : IsUnit (m : S)) (ζ : S) (hz : ζ ^ m = 1)
    (hpz : ∀ i, 0 < i → i < m → IsUnit (ζ ^ i - 1))
    (hf : ∀ z, g z = z → ∃ a, z = algebraMap S T a) (x : T) :
    ∃ (n : ℕ) (y : Fin n → T), (∑ i, y i) = x ∧ ∀ i, ∃ f, y i ^ m = algebraMap S T f := by
  have hgeom (i : ℕ) (hi : i ∈ range m) :
      (∑ j ∈ range m, (ζ ^ j) ^ i) = if i = 0 then (m : S) else 0 := by
    split
    next he => simp [he]
    next he =>
      simp_rw [← pow_mul, mul_comm _ i, pow_mul]
      apply (hpz i (Nat.pos_of_ne_zero he) (mem_range.mp hi)).mul_left_cancel
      rw [mul_zero, mul_comm, geom_sum_mul, ← pow_mul, mul_comm i, pow_mul, hz, one_pow, sub_self]
  let a := algebraMap S T
  obtain ⟨w, hw⟩ := (hu.map a).dvd (a := x)
  refine ⟨m, fun j ↦ part g w (ζ ^ j.val) m, ?_, fun j ↦ hf _ (invariant g hg w _
    (by rw [← pow_mul, mul_comm _ m, pow_mul, hz, one_pow]))⟩
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ part g w (ζ ^ j) m)]
  unfold part
  rw [sum_comm]
  simp_rw [← sum_mul, ← map_pow, ← map_sum]
  rw [sum_congr rfl (g := fun i ↦ a (if i = 0 then (m : S) else 0) * g^[i] w)
    (fun i hi ↦ by rw [hgeom i hi])]
  simp only [apply_ite a, map_zero, ite_mul, zero_mul, sum_ite_eq', mem_range, ite_eq_left hm,
    Function.iterate_zero_apply]
  exact hw.symm

end ScottishTwenty.Tame
end
