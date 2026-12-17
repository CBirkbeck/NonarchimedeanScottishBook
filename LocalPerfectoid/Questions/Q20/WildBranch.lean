module
public import LocalPerfectoid.Questions.Q20.WildCoordinate
import Mathlib.Tactic.Ring

/-! # A small translated eigenvector at a ramification point -/

@[expose] public section
namespace ScottishTwenty.Branch
open Kummer TauCeti.Perfectoid Fourier.Deep

variable {S T B : Type} [CommRing S] [CommRing T] [CommRing B] [Algebra S T]
    [Algebra T B] [IsIntegrallyClosedIn T B] {p : ℕ} [hp : Fact p.Prime]
    (D : Data p S) (g : T →ₐ[S] T) (hg : ∀ x, g^[p] x = x)
    (hf : ∀ x, g x = x → ∃ a : S, x = algebraMap S T a)
    (hB : IsUnit (p : B)) (hs : SwanSeminormal T)
local notation "j" => algebraMap S T

include hg hf hB hs in
theorem branch [IsIntegralPerfectoid p S] (n : ℕ) (ζ r : S) (hζ : ζ ^ p = 1)
    (hr : ζ - 1 = scale D.t n * r) (F : T) (hF : j ζ * g F = F) :
    ∃ y d h : T, g y - y = j r * d ∧ g d = j ζ * d ∧
      F * d = h ^ (p ^ 3 + 1) ∧ h ∣ d ^ p ∧ (p : T) ∣ h ^ (p ^ 3 * p) - j (D.t n) * F ^ p := by
  have := reduced_of_swan hs
  have he : g (F ^ p) = F ^ p := by
    have h := congrArg (fun z : T ↦ z ^ p) hF
    simpa only [mul_pow, ← map_pow, hζ, map_one, one_mul] using h
  obtain ⟨f, hf'⟩ := hf _ he
  obtain ⟨h, ⟨z, hz⟩, hh⟩ := sharp D f n 4 (by decide)
  rw [show p ^ 4 = p ^ 3 * p from pow_succ p 3] at hh hz
  have hh' := map_dvd j hh
  rw [map_natCast, map_sub, map_pow, map_mul, ← hf'] at hh'
  have h₁ : (j h) ^ (p ^ 3 * p + 1) = F ^ p * j z := by rw [← map_pow, hz, map_mul, hf']
  obtain ⟨d, hd, hd', hd''⟩ := divide hp.out.two_le hs F (j h) (j z) h₁
  have eg := eigen g.toRingHom hg hp.out.pos hF hd (by
    change g ((j h) ^ (p ^ 3 + 1)) = _
    rw [map_pow, AlgHom.commutes]) hd''
  change g d = _ at eg
  have hh₁ : d ^ p = j (h ^ (p - 1) * z) := by rw [hd', map_mul, map_pow]
  obtain ⟨a, y, hy⟩ := translate D j hB n hh₁
  refine ⟨y, d, j h, ?_, eg,
    hd, by rw [hd']; exact dvd_mul_of_dvd_left
             (dvd_pow_self _ (Nat.sub_pos_of_lt hp.out.one_lt).ne') _, hh'⟩
  have hu : IsUnit (algebraMap T B (j (scale D.t n))) :=
    D.unit_scale hp.out ((algebraMap T B).comp j) hB n
  apply cancel hu
  have he' : j ζ * d = j a + j (scale D.t n) * g y := by
    rw [← eg, hy, map_add, map_mul, AlgHom.commutes, AlgHom.commutes]
  rw [← mul_assoc, ← map_mul, ← hr, map_sub, map_one, sub_mul, one_mul, he']
  rw [mul_sub, show j a + j (scale D.t n) * g y - d =
    j (scale D.t n) * g y - (d - j a) by ring, hy, add_sub_cancel_left]

omit hp in
lemma power {R : Type} [CommRing R] [IsReduced R] {l : ℕ} (hp' : 0 < p) (hl : 0 < l)
    {F d h t : R} (he : F * d = h ^ (l + 1)) (hd : h ∣ d ^ p)
    (hh : h ^ (l * p) = t * F ^ p) : (d ^ p) ^ l = t ^ (l + 1) * F ^ p := by
  have hs := support_of_power (Nat.mul_pos hl hp') (show F ∣ h ^ (l * p) by
    rw [hh]; exact dvd_mul_of_dvd_right (dvd_pow_self _ hp'.ne') _)
  have hs' : SwanSeminormal.Supported F (d ^ p) := by
    obtain ⟨z, hz⟩ := hd
    intro x hx
    rw [hz, mul_right_comm, hs x hx, zero_mul]
  have ht : SwanSeminormal.Supported F (t ^ (l + 1) * F ^ p) := by
    intro x hx
    rw [mul_assoc, (show SwanSeminormal.Supported F F from fun _ h ↦ h).pow hp' _ hx, mul_zero]
  apply (hs'.pow hl).cancel (n := l * p) ht
  rw [← pow_mul, mul_comm p l, ← mul_pow, he, ← pow_mul, mul_comm (l + 1), pow_mul, hh, mul_pow,
    pow_succ (F ^ p), ← pow_mul, mul_comm p l]
  ring

end ScottishTwenty.Branch
end
