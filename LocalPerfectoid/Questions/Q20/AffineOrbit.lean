module
public import LocalPerfectoid.Questions.Q20.AffineTrace
import Mathlib.Tactic.Ring

/-! # The reduced orbit argument without a scalar loss -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Vertical

open TauCeti TauCeti.Perfectoid Kummer Fourier.Deep

open SwanSeminormal

variable {p : ℕ} [hp : Fact p.Prime] {S : Type} [CommRing S] [IsIntegralPerfectoid p S]
  (D : Data p S)

open Finset
variable {T : Type} [CommRing T] [Algebra S T] (g : T →ₐ[S] T)
    (hg : ∀ x, g^[p] x = x)
    (hf : ∀ x, g x = x → ∃ a : S, x = algebraMap S T a)
    (ζ : S) (hz : ζ ^ p = 1) (hv : Associated ((1 - ζ) ^ (p - 1)) (p : S))

local notation "j" => algebraMap S T

open Orbit

variable (hζ : ∑ i ∈ range p, ζ ^ i = 0)
    {R : Type} [CommRing R] [IsReduced R] (ρ : T →+* R) (h₀ : (p : R) = 0)
    (σ : R →+* R) (hσ : ∀ x, σ (ρ x) = ρ (g x))

variable (hfix : ∀ a, σ a = a → ∃ b, σ b = b ∧ b ^ p = a)

include h₀ hfix in
lemma weight {a b : R} (ha : σ a = a) {k r m : ℕ}
    (h : (p - 1) * (p * m) * r ≤ p ^ k)
    (hb : b ^ (p ^ k) = (((p - 1).factorial : R) * a ^ (p - 1)) ^ r) :
    ∃ w : R, σ w = w ∧ w * b ^ (p * m) = a := by
  cases subsingleton_or_nontrivial R with
  | inl H => exact ⟨0, map_zero _, H.elim _ _⟩
  | inr H =>
    have : CharP R p := (CharP.charP_iff_prime_eq_zero hp.out).mpr h₀
    let F := ((p - 1).factorial : R)
    have hu : IsUnit F := (IsUnit.natCast_factorial_iff_of_charP p).mpr
      (Nat.sub_lt hp.out.pos Nat.one_pos)
    let v := (↑hu.unit⁻¹ : R)
    have hv : v * F = 1 := hu.val_inv_mul
    have hv' : σ v = v := by
      apply hu.mul_right_cancel
      rw [hv]
      simpa only [F, map_mul, map_one, map_natCast] using congrArg σ hv
    let n := p ^ k - (p - 1) * (p * m) * r
    let d := v ^ (r * (p * m)) * a ^ n
    have hd : σ d = d := by unfold d; rw [map_mul, map_pow, map_pow, hv', ha]
    obtain ⟨w, hw, hw'⟩ := fixed_roots p σ hfix d hd k
    refine ⟨w, hw, iterateFrobenius_inj _ p k ?_⟩
    rw [iterateFrobenius_def, iterateFrobenius_def, mul_pow, hw', pow_right_comm b, hb,
      ← pow_mul, mul_pow, ← pow_mul a, show (p - 1) * (r * (p * m)) = (p - 1) * (p * m) * r by ring]
    change v ^ (r * (p * m)) * a ^ n * (F ^ (r * (p * m)) * a ^ _) = _
    rw [mul_mul_mul_comm, ← mul_pow, hv, one_pow, one_mul, ← pow_add, Nat.sub_add_cancel h]

include hg hf hz hv hζ h₀ hσ hfix in
theorem orbit (hs : SwanSeminormal T) (hu : Function.Surjective ρ)
    (hper : ∀ x, σ^[p] x = x) : ∀ x : R, ∃ y : R, y ^ p = x := by
  refine Orbit.surjective p h₀ σ hper hfix 1 (map_one _) (fun x y hy ↦
    ⟨y, by rw [← hy, one_mul]⟩) ?_
  intro c hc m _ _
  obtain ⟨x, rfl⟩ := hu c
  obtain ⟨y, hy, he⟩ := trace_power g hg hf ζ hz hζ ρ h₀ σ hσ x hc
  obtain ⟨k, r, hr, z, hz', he'⟩ := iterate_contract g hg hf ζ hz hv ρ h₀ hs y hy
    ((p - 1) * (p * m))
  rw [he, map_sub ρ (g z), ← hσ] at he'
  obtain ⟨w, hw, hw'⟩ := weight h₀ σ hfix hc hr he'
  refine ⟨ρ z, w, affine_fixed g ζ hz ρ h₀ σ hσ z hz', hw, ?_⟩
  rw [one_mul]
  exact hw'

end ScottishTwenty.Vertical
end
