module

public import LocalPerfectoid.Questions.Q20.VerticalBound
import Mathlib.Tactic.Ring

/-! # Contracting a displacement in the reduced special fibre -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Involution

open TauCeti TauCeti.Perfectoid Kummer Fourier.Deep

open SwanSeminormal

variable {R : Type} [CommRing R] [IsReduced R]

lemma displacement {d e z : R} {q : ℕ} (hq : 2 < q) (he : Supported d e)
    (hz : z ^ q = d ^ 2) (hd : d ^ 2 * e = d * z ^ (q - 1)) : e ^ q = d ^ (q - 2) := by
  have hd' : Supported d d := fun _ h ↦ h
  apply (he.pow (show 0 < q by omega)).cancel
    (hd'.pow (show 0 < q - 2 by omega)) (n := 2 * q)
  rw [pow_mul, ← mul_pow, hd, mul_pow, ← pow_mul, mul_comm (q - 1), pow_mul z,
    hz, ← pow_mul, ← pow_add, ← pow_mul, ← pow_add, show q + 2 * (q - 1) = 2 * q + (q - 2) by omega]

variable {S T : Type} [CommRing S] [CommRing T] [Algebra S T]
    [IsIntegralPerfectoid 2 S] (g : T →ₐ[S] T) (hg : ∀ x, g (g x) = x)
    (hf : ∀ x, g x = x → ∃ a : S, x = algebraMap S T a)
    (ρ : T →+* R) (h₂ : (2 : R) = 0)

local notation "j" => algebraMap S T

include hg hf in
omit [IsIntegralPerfectoid 2 S] in
lemma quadratic (x : T) : ∃ t c : S, x ^ 2 = j t * x + j c ∧ (x - g x) ^ 2 = j (t ^ 2 + 4 * c) := by
  obtain ⟨t, ht⟩ := hf (x + g x) (by rw [map_add, hg, add_comm])
  obtain ⟨c, hc⟩ := hf (-(x * g x)) (by rw [map_neg, map_mul, hg, mul_comm])
  refine ⟨t, c, ?_, ?_⟩
  · rw [← ht, ← hc]
    ring
  · rw [map_add, map_pow, map_mul, map_ofNat, ← ht, ← hc]
    ring

include hg hf h₂ in
/-- Each difference can be exchanged for one with a strictly smaller
relative exponent. No assumption on the kernel of 2 is needed. -/
theorem contract (hs : SwanSeminormal T) :
    ∃ k : ℕ, 2 < 2 ^ k ∧ ∀ x : T, ∃ y : T,
      ρ (y - g y) ^ (2 ^ k) = ρ (x - g x) ^ (2 ^ k - 2) := by
  obtain ⟨D⟩ := data_of_integral 2 S
  obtain ⟨m, hm, hc⟩ := uniform_collision (j)
  let k := 2 * m + 1
  let q := 2 ^ k
  have hq : k < q := Nat.lt_pow_self (by decide)
  have h₁ : 2 < q := by unfold k at hq; omega
  refine ⟨k, h₁, fun x ↦ ?_⟩
  obtain ⟨t, c, ht, hd⟩ := quadratic g hg hf x
  obtain ⟨a, ha⟩ := hc t c x ht
  let f := t ^ 2 + 4 * c
  obtain ⟨h, hh, he⟩ := unscaled D f k
  have hh' : j f ∣ j h ^ (q + 1) := by rw [← map_pow]; exact map_dvd _ hh
  obtain ⟨y, hy, hy'⟩ := divide_at hs hm (show 2 * m ≤ q by unfold k at hq; omega) ha hh'
  let d := ρ (x - g x)
  have hd' : d ^ 2 = ρ (j f) := by unfold d; rw [← map_pow, hd]
  have hz : ρ (j h) ^ q = d ^ 2 := by
    rw [hd', ← map_pow, ← map_pow, ← sub_eq_zero, ← map_sub, ← map_sub]
    have hzero : ρ (j (D.t 1)) = 0 := by
      have hh₂ : (2 : S) ∣ D.t 1 ^ 2 := by simpa using D.dvd_t 1
      have h' := map_dvd ρ (map_dvd (j) hh₂)
      rw [map_ofNat, map_ofNat, h₂, map_pow, map_pow, zero_dvd_iff] at h'
      exact IsReduced.eq_zero _ ⟨2, h'⟩
    exact zero_dvd_iff.mp (by rw [← hzero]; exact map_dvd _ (map_dvd _ he))
  refine ⟨y, displacement h₁ ?_ hz ?_⟩
  · have ht (u : T) (hu : j f ∣ u ^ (m * (q + 1))) : Supported d (ρ u) := by
      apply Branch.support_of_power (Nat.mul_pos hm (Nat.succ_pos q))
      rw [← map_pow]
      exact (dvd_pow_self _ (show (2 : ℕ) ≠ 0 by decide)).trans
        (hd' ▸ map_dvd ρ hu)
    have hg' := map_dvd g hy'
    rw [map_pow, AlgHom.commutes] at hg'
    intro z hzero
    rw [map_sub, sub_mul, ht y hy' z hzero, ht (g y) hg' z hzero, sub_self]
  · have he' := congrArg g hy
    rw [map_mul, map_mul, map_sub, map_pow, AlgHom.commutes, AlgHom.commutes,
      AlgHom.commutes] at he'
    rw [hd', ← map_mul, ← map_pow, ← map_mul]
    apply congrArg ρ
    rw [mul_sub, hy, he']
    ring

end ScottishTwenty.Involution
end
