module

public import LocalPerfectoid.Shared.PerfectoidStable
public import LocalPerfectoid.Shared.Obstruction

/-! # Laurent monomials supported on a clopen component

After restriction to one component, a scalar times a power of a unit
can be bounded even when the unrestricted product is unbounded. Write
the restricted term as a sum of two globally bounded Laurent terms.
-/

@[expose] public section
noncomputable section
namespace ScottishForty.Monomial
open TauCeti TauCeti.Huber Topology Filter LocalPerfectoid.ScottishBook.Obstruction

variable {R B : Type} [CommRing R] [CommRing B]

private theorem split_mul {e : B} (he : IsIdempotentElem e) (x y a b : B) :
    (e * x + (1 - e) * y) * (e * a + (1 - e) * b) = e * (x * a) + (1 - e) * (y * b) := by
  rw [add_mul, mul_add, mul_add, mul_mul_mul_comm e x e a, he.eq,
    mul_mul_mul_comm e x (1 - e) b, he.mul_one_sub_self,
    mul_mul_mul_comm (1 - e) y e a, mul_comm (1 - e) e, he.mul_one_sub_self,
    mul_mul_mul_comm (1 - e) y (1 - e) b, he.one_sub.eq, zero_mul, zero_mul, add_zero, zero_add]

private theorem split_pow {e : B} (he : IsIdempotentElem e) (x y : B) (n : ℕ) :
    (e * x + (1 - e) * y) ^ n = e * x ^ n + (1 - e) * y ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, split_mul he, pow_succ, pow_succ]

private theorem split_unit {e : B} (he : IsIdempotentElem e) (x y : Bˣ) :
    IsUnit (e * x + (1 - e) * y : B) := by
  refine IsUnit.of_mul_eq_one (e * ↑x⁻¹ + (1 - e) * ↑y⁻¹) ?_
  rw [split_mul he, Units.mul_inv, Units.mul_inv, mul_one, mul_one, add_sub_cancel]

variable [UniformSpace R] [IsUniformAddGroup R] [IsTopologicalRing R] [IsTateRing R]
    [CompleteSpace R] [T2Space R] [TopologicalSpace B] [IsTopologicalRing B]

private theorem inverse_bound {z : R} (h : IsTopologicallyNilpotent z) :
    ∃ c : R, IsPowerBounded c ∧ (1 - z) * c = 1 := by
  obtain ⟨c, hc⟩ := h.isUnit_one_sub.exists_right_inv
  have ht := h.mul_const c
  rw [zero_mul] at ht
  obtain ⟨n, hn⟩ :=
    (ht.eventually_mem ((isOpen_powerBoundedSubring R).mem_nhds (zero_mem _))).exists
  have hs : (∑ i ∈ Finset.range n, z ^ i) ∈ powerBoundedSubring R :=
    Subring.sum_mem _ fun i _ ↦ pow_mem (mem_powerBoundedSubring.mpr
      (IsPowerBounded.of_isTopologicallyNilpotent h)) i
  have he : ∑ i ∈ Finset.range n, z ^ i = (1 - z ^ n) * c := by
    rw [← mul_neg_geom_sum, mul_assoc, mul_comm _ c, ← mul_assoc, hc, one_mul]
  refine ⟨c, mem_powerBoundedSubring.mp ?_, hc⟩
  rw [he, sub_mul, one_mul] at hs
  exact sub_add_cancel c (z ^ n * c) ▸ add_mem hs hn

/-- Splitting the coefficient and the unit separately would require a bound on
the unwanted components. Choosing a small unit there makes both terms bounded. -/
theorem supported [NonarchimedeanAddGroup B] (p : ℕ) (hp : p ≠ 0) (ρ : R →+* B) (hρ : Continuous ρ)
    (a : R) (e : B) (he : IsIdempotentElem e) (u : Bˣ)
    (hb : IsPowerBounded (e * (ρ a * (u : B) ^ p))) :
    ∃ (b c : R) (v w : Bˣ),
      IsPowerBounded (ρ b * (v : B) ^ p) ∧ IsPowerBounded (ρ c * (w : B) ^ p) ∧
      e * (ρ a * (u : B) ^ p) = ρ b * (v : B) ^ p + ρ c * (w : B) ^ p := by
  obtain ⟨t, ht⟩ := IsTateRing.exists_isPseudoUniformizer (A := R)
  have h := ht.isTopologicallyNilpotent.pow hp
  obtain ⟨d, hd, hd'⟩ := inverse_bound h
  have hs := h.mul_const a
  rw [zero_mul] at hs
  obtain ⟨n, hn⟩ :=
    (hs.eventually_mem ((isOpen_powerBoundedSubring R).mem_nhds (zero_mem _))).exists
  let f := Units.map ρ.toMonoidHom ht.isUnit.unit
  have hf : (f : B) = ρ t := rfl
  have hg : IsPowerBounded (ρ t ^ p) := by
    rw [← map_pow]
    exact (IsPowerBounded.of_isTopologicallyNilpotent h).map_of_isTateRing hρ.continuousAt
  have hn' : IsPowerBounded (ρ a * ((f : B) ^ n) ^ p) := by
    rw [hf, pow_right_comm, ← map_pow, ← map_pow, mul_comm, ← map_mul]
    exact (mem_powerBoundedSubring.mp hn).map_of_isTateRing hρ.continuousAt
  have hβ := (powerBounded_idempotent he.one_sub).mul hn'
  have hδ := hd.map_of_isTateRing hρ.continuousAt
  have hv := split_unit he u (f ^ n)
  have hw := split_unit he (f * u) (f ^ n)
  refine ⟨d * a, -(d * a), hv.unit, hw.unit, ?_, ?_, ?_⟩
  · rw [IsUnit.unit_spec, map_mul, Units.val_pow_eq_pow_val, split_pow he]
    convert hδ.mul (hb.add hβ) using 1
    ring
  · rw [IsUnit.unit_spec, map_neg, map_mul, Units.val_pow_eq_pow_val, Units.val_mul, split_pow he,
      mul_pow, hf]
    rw [hf] at hβ
    convert (hδ.mul ((hg.mul hb).add hβ)).neg using 1
    ring
  · rw [IsUnit.unit_spec, IsUnit.unit_spec, map_neg, map_mul, Units.val_pow_eq_pow_val,
      Units.val_mul, split_pow he, split_pow he, mul_pow, hf]
    have H := congrArg ρ hd'
    rw [map_mul, map_sub, map_one, map_pow] at H
    linear_combination -(e * ρ a * (u : B) ^ p) * H

end ScottishForty.Monomial
end
