module

public import LocalPerfectoid.Questions.Q20.AffineStep
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Uniform contraction of cyclic affine displacements -/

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

variable {R : Type} [CommRing R] [IsReduced R] (ρ : T →+* R) (h₀ : (p : R) = 0)

include hg hf hz hv h₀ in
theorem contract (hs : SwanSeminormal T) :
    ∃ k : ℕ, p < p ^ k ∧ ∀ x : T, IsAffine g ζ x → ∃ y : T, IsAffine g ζ y ∧
      ρ (g y - y) ^ (p ^ k) = ρ (g x - x) ^ (p ^ k - p) := by
  have := reduced_of_swan hs
  obtain ⟨D⟩ := data_of_integral p S
  obtain ⟨m, hm, hc⟩ := exponent ζ hv T
  let k := 2 * (m * p) + p
  let q := p ^ k
  have hq : k < q := Nat.lt_pow_self hp.out.one_lt
  have h₁ : p < q := by unfold k at hq; omega
  refine ⟨k, h₁, fun x hx ↦ ?_⟩
  obtain ⟨f, hf'⟩ := hf _ (fixed_power g ζ hz hx)
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := norm_power g hg hf ζ ha
  have ed : g x - x = j a - j (1 - ζ) * x := by rw [ha, map_sub, map_one]; ring
  rw [ed] at hb
  obtain ⟨c, hc'⟩ := hc a b x hb
  have hm' : 0 < m * p := Nat.mul_pos hm hp.out.pos
  have hd : j f ∣ (x - j c) ^ (m * p) := by
    rw [← hf', ed, pow_mul]
    exact pow_dvd_pow_of_dvd hc' _
  obtain ⟨h, hh, he⟩ := unscaled D f k
  have hh' : j f ∣ j h ^ (q + 1) := by rw [← map_pow]; exact map_dvd _ hh
  obtain ⟨y, hy, hy'⟩ := Involution.divide_at hs hm'
    (show 2 * (m * p) ≤ q by unfold k at hq; omega) hd hh'
  have hy₁ : j f * y = (x - j c) * j (h ^ (q - 1)) := by rw [map_pow]; exact hy
  have hya : IsAffine g ζ y := by
    apply affine_quotient g hg hf ζ (a := a + ζ * c - c) _ hy₁
      (Branch.support_of_power (Nat.mul_pos hm' (Nat.succ_pos _)) hy')
    rw [map_sub, AlgHom.commutes, ha, map_sub, map_add, map_mul]
    ring
  let d := ρ (g x - x)
  have hd' : d ^ p = ρ (j f) := by unfold d; rw [← map_pow, hf']
  have hz' : ρ (j h) ^ q = d ^ p := by
    rw [hd', ← map_pow, ← map_pow, ← sub_eq_zero, ← map_sub, ← map_sub]
    have hzero : ρ (j (D.t 1)) = 0 := by
      have hh₂ : (p : S) ∣ D.t 1 ^ p := by simpa using D.dvd_t 1
      have h' := map_dvd ρ (map_dvd (j) hh₂)
      rw [map_natCast, map_natCast, h₀, map_pow, map_pow, zero_dvd_iff] at h'
      exact IsReduced.eq_zero _ ⟨p, h'⟩
    exact zero_dvd_iff.mp (by rw [← hzero]; exact map_dvd _ (map_dvd _ he))
  refine ⟨y, hya, displacement h₁ ?_ hz' ?_⟩
  · have ht (u : T) (hu : j f ∣ u ^ (m * p * (q + 1))) : Supported d (ρ u) := by
      apply Branch.support_of_power (Nat.mul_pos hm' (Nat.succ_pos q))
      rw [← map_pow]
      exact (dvd_pow_self _ hp.out.ne_zero).trans (hd' ▸ map_dvd ρ hu)
    have hg' := map_dvd g hy'
    rw [map_pow, AlgHom.commutes] at hg'
    intro z hzero
    rw [map_sub, sub_mul, ht (g y) hg' z hzero, ht y hy' z hzero, sub_self]
  · have he' := congrArg g hy
    rw [map_mul, map_mul, map_sub, map_pow, AlgHom.commutes, AlgHom.commutes,
      AlgHom.commutes] at he'
    rw [hd', ← map_mul, ← map_pow, ← map_mul]
    apply congrArg ρ
    rw [mul_sub, hy, he']
    ring

lemma shift_powers (a p n : ℕ) :
    a ^ n * (a + p * n) ≤ (a + p) ^ n * a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    calc
      _ ≤ a ^ n * (a + p * n) * (a + p) := by
        rw [mul_assoc, mul_assoc]
        exact Nat.mul_le_mul_left _ (by nlinarith [Nat.zero_le (p ^ 2 * n)])
      _ ≤ _ := by rw [mul_right_comm _ (a + p) a]; exact Nat.mul_le_mul_right _ ih

lemma gain (q : ℕ) (hq : p < q) (N : ℕ) :
    ∃ n : ℕ, N * (q - p) ^ n ≤ q ^ n := by
  let n := N * (q - p)
  refine ⟨n, ?_⟩
  apply (Nat.mul_le_mul_right_iff (show 0 < q - p by omega)).mp
  rw [mul_comm N, mul_assoc]
  refine (Nat.mul_le_mul_left _ (show N * (q - p) ≤ (q - p) + p * n from
    (Nat.le_mul_of_pos_left n hp.out.pos).trans (Nat.le_add_left _ _))).trans ?_
  simpa only [Nat.sub_add_cancel hq.le] using shift_powers (q - p) p n

include hg hf hz hv h₀ in
theorem iterate_contract (hs : SwanSeminormal T) (x : T) (hx : IsAffine g ζ x) (N : ℕ) :
    ∃ k r : ℕ, N * r ≤ p ^ k ∧ ∃ y : T, IsAffine g ζ y ∧
      ρ (g y - y) ^ (p ^ k) = ρ (g x - x) ^ r := by
  obtain ⟨k, hk, h⟩ := contract g hg hf ζ hz hv ρ h₀ hs
  let q := p ^ k
  have step (n : ℕ) : ∃ y : T, IsAffine g ζ y ∧
      ρ (g y - y) ^ (q ^ n) = ρ (g x - x) ^ ((q - p) ^ n) := by
    induction n with
    | zero => exact ⟨x, hx, by simp⟩
    | succ n ih =>
      obtain ⟨z, ha, hz⟩ := ih
      obtain ⟨y, hb, hy⟩ := h z ha
      refine ⟨y, hb, ?_⟩
      change ρ (g y - y) ^ q = ρ (g z - z) ^ (q - p) at hy
      rw [pow_succ' q, pow_mul, hy, ← pow_mul, mul_comm (q - p), pow_mul, hz,
        ← pow_mul, ← pow_succ]
  obtain ⟨n, hn⟩ := gain q hk N
  refine ⟨k * n, (q - p) ^ n, ?_, ?_⟩
  · rw [pow_mul]; exact hn
  rw [pow_mul]
  exact step n

end ScottishTwenty.Vertical
end
