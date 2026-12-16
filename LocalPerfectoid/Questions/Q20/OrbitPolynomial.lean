module

public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! # Norm polynomial for a cyclic orbit -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Tame
open Polynomial Finset Function

variable {S T C : Type} [CommRing S] [CommRing T] [CommRing C]
    [Algebra S T] [Algebra S C] [Algebra T C] [IsScalarTower S T C]
    (g : T →ₐ[S] T) {m : ℕ}

/-- The polynomial of all iterates in one period. -/
def orbit (m : ℕ) (c : T) : T[X] :=
  ∑ k ∈ range m, Polynomial.C (g^[k] c) * X ^ k

theorem orbit_map (m : ℕ) (c : T) :
    (orbit g m c).map g.toRingHom = orbit g m (g c) := by
  simp only [orbit, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, map_C,
    map_X, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  apply sum_congr rfl
  intro k _
  rw [← iterate_succ_apply' g k c, iterate_succ_apply]

omit [Algebra S C] [IsScalarTower S T C] in
theorem rotate (hm : m ≠ 0) (hg : ∀ x, g^[m] x = x)
    (w : C) (hw : w ^ m = 1) (c : T) :
    w * aeval w (orbit g m (g c)) = aeval w (orbit g m c) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  simp only [orbit, map_sum, map_mul, map_pow, aeval_C, aeval_X, Finset.mul_sum]
  have H (i : ℕ) :
      w * (algebraMap T C (g^[i] (g c)) * w ^ i) =
      algebraMap T C (g^[i + 1] c) * w ^ (i + 1) := by
    rw [iterate_succ_apply, pow_succ]
    ring
  simp only [H]
  rw [sum_range_succ, hg, hw]
  conv_rhs => rw [sum_range_succ']
  simp

/-- The product of the cyclic shifts is defined over the fixed ring. -/
theorem norm_lifts (hm : m ≠ 0) (hg : ∀ x, g^[m] x = x)
    (fix : ∀ x, g x = x → ∃ s : S, algebraMap S T s = x) (c : T) :
    ∃ Q : S[X], Q.map (algebraMap S T) = ∏ i ∈ range m, orbit g m (g^[i] c) := by
  let P (i : ℕ) := orbit g m (g^[i] c)
  have H : (∏ i ∈ range m, P i).map g.toRingHom = ∏ i ∈ range m, P i := by
    have hp (i : ℕ) : (P i).map g.toRingHom = P (i + 1) := by
      rw [show P i = orbit g m (g^[i] c) from rfl, orbit_map, ← iterate_succ_apply' g i c]
    rw [Polynomial.map_prod]
    simp only [hp]
    have he : P m = P 0 := by simp only [P, hg, iterate_zero_apply]
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    rw [prod_range_succ, he, prod_range_succ']
  apply (mem_lifts _).mp
  rw [lifts_iff_coeff_lifts]
  intro n
  apply fix
  have hh := congrArg (fun p : T[X] ↦ p.coeff n) H
  rw [coeff_map] at hh
  exact hh

/-- The `m`-th power of the orbit sum at any `m`-th root of unity descends to the base. -/
theorem orbit_pow (hm : m ≠ 0) (hg : ∀ x, g^[m] x = x)
    (fix : ∀ x, g x = x → ∃ s : S, algebraMap S T s = x)
    (w : C) (hw : w ^ m = 1) (c : T) :
    ∃ Q : S[X], aeval w Q = (aeval w (orbit g m c)) ^ m := by
  have H (i : ℕ) :
      w ^ i * aeval w (orbit g m (g^[i] c)) = aeval w (orbit g m c) := by
    induction i with
    | zero => simp
    | succ i ih => rw [iterate_succ_apply', pow_succ, mul_assoc, rotate g hm hg w hw, ih]
  obtain ⟨Q, hQ⟩ := norm_lifts g hm hg fix c
  refine ⟨(∏ i ∈ range m, X ^ i) * Q, ?_⟩
  have ht : aeval w Q = aeval w (Q.map (algebraMap S T)) :=
    aeval_eq_aeval_map (IsScalarTower.algebraMap_eq S T C).symm Q w
  rw [map_mul, ht, hQ, map_prod, map_prod, ← prod_mul_distrib]
  simp only [map_pow, aeval_X, H, prod_const, card_range]

end ScottishTwenty.Tame
end
