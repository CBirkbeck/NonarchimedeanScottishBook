module
public import LocalPerfectoid.Questions.Q20.VerticalStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Iteration of the displacement estimate -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Involution

open TauCeti TauCeti.Perfectoid Kummer Fourier.Deep

lemma shift_powers (a n : ℕ) :
    a ^ n * (a + 2 * n) ≤ (a + 2) ^ n * a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    calc
      _ ≤ a ^ n * (a + 2 * n) * (a + 2) := by
        rw [mul_assoc, mul_assoc]
        exact Nat.mul_le_mul_left _ (by nlinarith)
      _ ≤ _ := by rw [mul_right_comm _ (a + 2) a]; exact Nat.mul_le_mul_right _ ih

lemma gain (q : ℕ) (hq : 2 < q) :
    2 * (q - 2) ^ q ≤ q ^ q := by
  apply (Nat.mul_le_mul_right_iff (show 0 < q - 2 by omega)).mp
  rw [mul_comm 2, mul_assoc]
  refine (Nat.mul_le_mul_left _ (show 2 * (q - 2) ≤ (q - 2) + 2 * q by omega)).trans ?_
  simpa only [Nat.sub_add_cancel hq.le] using shift_powers (q - 2) q

variable {S T R : Type} [CommRing S] [CommRing T] [CommRing R] [IsReduced R]
    [Algebra S T] [IsIntegralPerfectoid 2 S] (g : T →ₐ[S] T) (hg : ∀ x, g (g x) = x)
    (hf : ∀ x, g x = x → ∃ a : S, x = algebraMap S T a)
    (ρ : T →+* R) (h₂ : (2 : R) = 0)

local notation "j" => algebraMap S T

include hg hf h₂ in
theorem iterate_contract (hs : SwanSeminormal T) (x : T) :
    ∃ k r : ℕ, 2 * r ≤ 2 ^ k ∧ ∃ y : T,
      ρ (y - g y) ^ (2 ^ k) = ρ (x - g x) ^ r := by
  obtain ⟨k, hk, h⟩ := contract g hg hf ρ h₂ hs
  let q := 2 ^ k
  have step (n : ℕ) : ∃ y : T, ρ (y - g y) ^ (q ^ n) = ρ (x - g x) ^ ((q - 2) ^ n) := by
    induction n with
    | zero => exact ⟨x, by simp⟩
    | succ n ih =>
      obtain ⟨z, hz⟩ := ih
      obtain ⟨y, hy⟩ := h z
      refine ⟨y, ?_⟩
      change ρ (y - g y) ^ q = ρ (z - g z) ^ (q - 2) at hy
      rw [pow_succ' q, pow_mul, hy, ← pow_mul, mul_comm (q - 2), pow_mul, hz,
        ← pow_mul, ← pow_succ]
  refine ⟨k * q, (q - 2) ^ q, ?_, ?_⟩
  · rw [pow_mul]; exact gain q hk
  rw [pow_mul]
  exact step q

include h₂ in
omit [IsReduced R] in
lemma scalar (k : ℕ) (a : S) : ∃ b : S, ρ (j b) ^ (2 ^ k) = ρ (j a) := by
  obtain ⟨D⟩ := data_of_integral 2 S
  obtain ⟨b, c, hb⟩ := approx_pow D a k
  refine ⟨b, ?_⟩
  rw [← hb, map_add, map_pow, map_mul, map_natCast, map_add, map_pow, map_mul, map_natCast,
    Nat.cast_ofNat, h₂, zero_mul, add_zero]

include hg hf h₂ in
lemma fixed [CharP R 2] (x : T) (hx : ρ (x - g x) = 0) : ∃ a : S, ρ x = ρ (j a) := by
  rw [map_sub, sub_eq_zero] at hx
  obtain ⟨a, ha⟩ := hf (x * g x) (by rw [map_mul, hg, mul_comm])
  obtain ⟨b, hb⟩ := scalar ρ h₂ 1 a
  refine ⟨b, frobenius_inj R 2 ?_⟩
  rw [pow_one, ← ha, map_mul, ← hx, ← sq] at hb
  exact hb.symm

include hg hf h₂ in
/-- Every element in the image in an arbitrary reduced characteristic-two
ring has a square root in the same image. The map need not be equivariant. -/
theorem fibre_root (hs : SwanSeminormal T) (x : T) :
    ∃ y : T, ρ x = ρ y ^ 2 := by
  cases subsingleton_or_nontrivial R with
  | inl h => exact ⟨x, h.elim _ _⟩
  | inr h =>
    have : CharP R 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by simpa using h₂)
    obtain ⟨k, r, hr, y, hy⟩ := iterate_contract g hg hf ρ h₂ hs x
    obtain ⟨t, ht⟩ := hf (x + g x) (by rw [map_add, hg, add_comm])
    obtain ⟨b, hb⟩ := scalar ρ h₂ k t
    have hd : ρ (j b) ^ (2 ^ k) = ρ (x - g x) := by
      rw [hb, ← ht, map_add, map_sub]
      have h2 := congrArg (fun z : R ↦ z * ρ (g x)) h₂
      rw [two_mul, zero_mul] at h2
      linear_combination h2
    let u := b ^ (2 ^ k - 2 * r)
    have he : ρ (j u) * ρ (y - g y) ^ 2 = ρ (x - g x) := by
      apply iterateFrobenius_inj R 2 k
      rw [iterateFrobenius_def, iterateFrobenius_def]
      unfold u
      rw [mul_pow, map_pow, map_pow, pow_right_comm _ _ (2 ^ k), hd,
        pow_right_comm _ _ (2 ^ k), hy, ← pow_mul, mul_comm r, ← pow_add, Nat.sub_add_cancel hr]
    have he' : ρ ((x - j u * y ^ 2) - g (x - j u * y ^ 2)) = 0 := by
      rw [map_sub g, map_mul g, map_pow g, AlgHom.commutes,
        show (x - j u * y ^ 2) - (g x - j u * (g y) ^ 2) = x - g x - j u * (y ^ 2 - (g y) ^ 2) by
        ring,
        map_sub ρ, map_mul ρ, map_sub ρ (y ^ 2), map_pow ρ, map_pow ρ, ← sub_pow_char, ← map_sub,
        he, sub_self]
    obtain ⟨a, ha⟩ := fixed g hg hf ρ h₂ _ he'
    obtain ⟨a', ha'⟩ := scalar ρ h₂ 1 a
    obtain ⟨u', hu'⟩ := scalar ρ h₂ 1 u
    rw [pow_one] at ha' hu'
    rw [map_sub ρ, map_mul ρ, map_pow ρ y] at ha
    refine ⟨j a' + j u' * y, ?_⟩
    rw [map_add, map_mul, add_pow_char, mul_pow, ha', hu']
    exact sub_eq_iff_eq_add.mp ha

end ScottishTwenty.Involution
end
