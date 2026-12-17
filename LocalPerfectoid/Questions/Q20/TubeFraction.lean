module
public import LocalPerfectoid.Questions.Q20.TubePowers

/-! # Tubes around an equation with compatible roots -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Purity.Tube
open Polynomial Function TauCeti
open scoped nonZeroDivisors

variable {M K : Type} [CommRing M] [CommRing K] [Algebra M K]
    {p : ℕ} [hp : Fact p.Prime] {π : M} (hd : π ^ p ∣ (p : M))
    (hf : Bijective (frobeniusModPow p hd))

variable (u q : ℕ → M) (hu : ∀ n, u (n + 1) ^ p = u n) (hu₀ : u 0 = π)
    (hq : ∀ n, q (n + 1) ^ p = q n) (hr : π ∈ M⁰) (h : ∀ a, π ∣ q 0 * a → π ∣ a)
    [IsLocalization.Away π K] (j : ℕ)

include hu hu₀ in
lemma unit_at (K : Type) [CommRing K] [Algebra M K] [IsLocalization.Away π K] (n : ℕ) :
    IsUnit (algebraMap M K (u n ^ j)) := by
  rw [map_pow]
  apply IsUnit.pow
  apply isUnit_of_dvd_unit (map_dvd _ (dvd_pow_self (u n) (pow_pos hp.out.pos n).ne'))
  rw [tower_pow hu, hu₀]
  exact IsLocalization.Away.algebraMap_isUnit π

def frac (K : Type) [CommRing K] [Algebra M K] [IsLocalization.Away π K] (n : ℕ) : K :=
  ↑(unit_at u hu hu₀ j K n).unit⁻¹ * algebraMap M K (q n)

variable (K : Type) [CommRing K] [Algebra M K] [IsLocalization.Away π K]
local notation "x" => frac u q hu hu₀ j K

lemma equation (n : ℕ) : algebraMap M K (u n ^ j) * x n = algebraMap M K (q n) := by
  change ((unit_at u hu hu₀ j K n).unit : K) * _ = _
  rw [frac, ← mul_assoc, Units.mul_inv, one_mul]

include hq in
theorem next (n : ℕ) : x (n + 1) ^ p = x n := by
  apply (unit_at u hu hu₀ j K n).mul_left_cancel
  rw [equation, ← hq n, map_pow (algebraMap M K) (q _), ← equation u q hu hu₀ j K (n + 1), mul_pow,
    ← map_pow,
    pow_right_comm (u (n + 1)), hu n]

include hu hq hr h hu₀ in
theorem pair_at (i : ℕ) :
    u i ^ j ∈ M⁰ ∧ ∀ a, u i ^ j ∣ q i * a → u i ^ j ∣ a := by
  subst π
  exact pair hu hq hr h j i

include hq hr h hf in
theorem frac_bijective :
    Bijective (frobeniusModPow p (base_dvd hd (chain M x))) := by
  apply chain_bijective hd hf x (next u q hu hu₀ hq j K)
    (IsLocalization.injective K (Submonoid.powers_le.mpr hr))
  intro i
  refine ⟨u (i + 1) ^ j, q (i + 1), ?_, ?_, equation u q hu hu₀ j K _⟩
  · rw [pow_right_comm, hu]
    exact (pair_at u q hu hu₀ hq hr h j i).1
  · rw [pow_right_comm, hu, hq]
    exact (pair_at u q hu hu₀ hq hr h j i).2

end ScottishTwenty.Purity.Tube
end
