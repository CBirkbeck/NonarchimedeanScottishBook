module
public import LocalPerfectoid.Questions.Q20.TubeNested

/-! # A nested family of integral rings killing one equation -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Purity.Tube
open Polynomial Function TauCeti
open scoped nonZeroDivisors

variable {M : Type} [CommRing M]
    {p : ℕ} [hp : Fact p.Prime] {π : M} (hd : π ^ p ∣ (p : M))
    (hf : Bijective (frobeniusModPow p hd))

variable (u : ℕ → M) (hu : ∀ n, u (n + 1) ^ p = u n) (hu₀ : u 0 = π)
    (Q : ℕ → ℕ → M) (hq : ∀ k n, Q k (n + 1) ^ p = Q k n)
    (hr : π ∈ M⁰) (h : ∀ k a, π ∣ Q k 0 * a → π ∣ a)
    (K : Type) [CommRing K] [Algebra M K] [IsLocalization.Away π K]
    {f : M} (ha : ∀ k, Approx p (k + 2) f (Q k 0))

local notation "j" => (algebraMap M K)
local notation "x" => (fun k : ℕ ↦ frac u (Q k) hu hu₀ (k + 1) K)
local notation "S" => (fun k : ℕ ↦ chain M (x k))

lemma equation_zero (k : ℕ) : j π ^ (k + 1) * x k 0 = j (Q k 0) := by
  have eq := equation u (Q k) hu hu₀ (k + 1) K 0
  rwa [hu₀, map_pow] at eq

include hf hr hq h in
theorem level_bijective (k : ℕ) : Bijective (frobeniusModPow p (base_dvd hd (S k))) :=
  frac_bijective hd hf u (Q k) hu hu₀ (hq k) hr (h k) (k + 1) K

include hf hr hq h ha in
theorem nested : Monotone S := by
  apply monotone_nat_of_le_succ
  intro k
  have hi := (level_bijective hd hf u hu hu₀ Q hq hr h K (k + 1)).1
  have hm : x k 0 ∈ S (k + 1) :=
    in_of_comparison hd _ hi (ha k) (ha (k + 1)) (here (x (k + 1)) M 0)
      (equation_zero u hu hu₀ Q K (k + 1)) (.inr (equation_zero u hu hu₀ Q K k))
  refine iSup_le fun n ↦ part_le _ ?_
  apply in_of_pow hd _ hi (n := n)
  rw [tower_pow (next u (Q k) hu hu₀ (hq k) (k + 1) K)]
  exact hm

include hf hr hq h ha in
theorem level_divisible (k : ℕ) :
    (algebraMap M (↥(⨆ i, S i)) π) ^ k ∣ algebraMap M (↥(⨆ i, S i)) f := by
  let y := (IsLocalization.Away.invSelf π : K) ^ (k + 1) * j f
  have he : j π ^ (k + 1) * y = j f := by
    unfold y
    rw [← mul_assoc, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, one_mul]
  have hi := (level_bijective hd hf u hu hu₀ Q hq hr h K (k + 1)).1
  have hm : y ∈ S (k + 1) :=
    in_of_comparison hd _ hi (ha k) (ha (k + 1)) (here (x (k + 1)) M 0)
      (equation_zero u hu hu₀ Q K (k + 1)) (.inl he)
  apply dvd_trans (pow_dvd_pow _ (Nat.le_succ k))
  exact ⟨⟨y, le_iSup S (k + 1) hm⟩, Subtype.ext he.symm⟩

include hf hr hq h ha in
theorem levels_bijective : Bijective (frobeniusModPow p (base_dvd hd (⨆ i, S i))) :=
  union_bijective hd S (nested hd hf u hu hu₀ Q hq hr h K ha)
    (level_bijective hd hf u hu hu₀ Q hq hr h K)

end ScottishTwenty.Purity.Tube
end
