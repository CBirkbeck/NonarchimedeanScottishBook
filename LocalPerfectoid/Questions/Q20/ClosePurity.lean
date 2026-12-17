module
public import TauCeti.RingTheory.Perfectoid.Away
import Mathlib.Tactic.Ring

/-! # Closeness of two approximate roots on a common localization -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Purity
open TauCeti
open scoped nonZeroDivisors

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
  {p : ℕ} [hp : Fact p.Prime] {π : R} [IsLocalization.Away π S]
  (hr : π ∈ R⁰) (hd : π ^ p ∣ (p : R)) (hf : Function.Injective (frobeniusModPow p hd))

local notation "U" => awayCompleteIntegralClosure π S
local notation "j" => algebraMap R S

include hr hf in
theorem mul_away {x : S} (hx : x ∈ U) : j π * x ∈ (⊥ : Subalgebra R S) := by
  obtain ⟨m, hm⟩ := mem_awayCompleteIntegralClosure.mp hx
  have hc := (frobeniusModPow_injective_iff_isPRootClosed hd S hr).mp hf
  apply hc.mem_of_pow_pow_mem (n := m)
  rw [mul_pow]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.lt_pow_self hp.out.one_lt (n := m)).le
  have he : j π ^ (p ^ m) = j π ^ k * j (π ^ m) := by rw [map_pow, ← pow_add, add_comm k, ← hk]
  rw [he, mul_assoc, ← Algebra.smul_def]
  obtain ⟨u, hu⟩ := hm (p ^ m)
  rw [← hu, ← map_pow, ← map_mul]
  exact Subalgebra.algebraMap_mem _ _

include hr hf in
theorem almost_away (t : R) (ht : t ^ p = π) {x : S} (hx : x ^ p ∈ U) :
    j t * x ∈ (⊥ : Subalgebra R S) := by
  apply ((frobeniusModPow_injective_iff_isPRootClosed hd S hr).mp hf).mem_of_pow_mem
  rw [mul_pow, ← map_pow, ht]
  exact mul_away hr hd hf hx

include hr hf in
/-- All coefficients are in the complete integral closure. The conclusion
holds in the original localization lattice after a single fractional loss. -/
theorem close (t : R) (ht : t ^ p = π) {x y e : S}
    (hx : x ∈ U) (hy : y ∈ U) (he : e ∈ U) (h : x ^ p - y ^ p = (j π) ^ p * e) :
    ∃ b : R, x - y = j (t * b) := by
  obtain ⟨a, ha⟩ := exists_add_pow_prime_eq hp.out
    (⟨x - y, sub_mem hx hy⟩ : U) (⟨y, hy⟩ : U)
  have h₁ := congrArg (fun r : U ↦ (r : S)) ha
  simp only [Subalgebra.coe_add, Subalgebra.coe_pow, Subalgebra.coe_mul, show ((p : U) : S) =
    (p : S) from map_natCast (U).val p,
    sub_add_cancel] at h₁
  obtain ⟨b, hb⟩ := (show π ^ p ∣ (p : R) from hd)
  have h₂ : (p : S) = (j π) ^ p * j b := by rw [← map_pow, ← map_mul, ← hb, map_natCast]
  let u := (IsLocalization.Away.algebraMap_isUnit (S := S) π).unit
  let z := (x - y) * (↑u⁻¹ : S)
  have hz : (j π) * z = x - y := by
    change (u : S) * ((x - y) * ↑u⁻¹) = _
    rw [mul_left_comm, Units.mul_inv, mul_one]
  have hz' : z ^ p ∈ U := by
    have h₃ : z ^ p = e - j b * (x - y) * y * a.val := by
      apply (u.isUnit.pow p).mul_left_cancel
      change (j π) ^ p * z ^ p = (j π) ^ p * _
      rw [← mul_pow, hz, mul_sub, ← h]
      rw [h₂] at h₁
      linear_combination -h₁
    rw [h₃]
    exact sub_mem he (mul_mem (mul_mem (mul_mem (Subalgebra.algebraMap_mem _ _)
      (sub_mem hx hy)) hy) a.property)
  obtain ⟨r, hr'⟩ := almost_away hr hd hf t ht hz'
  change j r = j t * z at hr'
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hp.out.two_le
  refine ⟨t ^ m * r, ?_⟩
  rw [map_mul, map_mul, map_pow, hr', ← hz, ← ht, hm, map_pow]
  ring

end ScottishTwenty.Purity
end
