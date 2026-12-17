module
public import LocalPerfectoid.Questions.Q20.WildScale
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Frobenius for a wildly ramified quadratic equation -/

@[expose] public section
namespace ScottishTwenty.Wild
open TauCeti.Perfectoid Kummer Fourier.Deep

variable {S T A B : Type} [CommRing S] [CommRing T] [CommRing A] [CommRing B]
    [Algebra S A] [IsIntegrallyClosedIn S A] [Algebra T B] [IsIntegrallyClosedIn T B]
    [IsIntegralPerfectoid 2 S] (D : Data 2 S) (j : S →+* T)
    (hA : IsUnit (2 : A)) (hB : IsUnit (2 : B)) (hs : SwanSeminormal T)

include hs hA hB in
theorem quadratic {b : T} {t c : S} (hb : b ^ 2 = j t * b + j c) :
    Good 2 (j (D.t 7)) b := by
  have := reduced_of_swan hs
  let f := t ^ 2 + 4 * c
  obtain ⟨h, ⟨z, hh⟩, hc⟩ := sharp D f 9 2 (by decide)
  change h ^ 5 = (t ^ 2 + 4 * c) * z at hh
  rw [Nat.cast_ofNat] at hc
  change (2 : S) ∣ h ^ 4 - D.t 9 * (t ^ 2 + 4 * c) at hc
  let d := 2 * b - j t
  have hd : d ^ 2 = j (t ^ 2 + 4 * c) := by
    unfold d
    rw [map_add, map_mul, map_ofNat, map_pow]
    linear_combination 4 * hb
  have h₁ : (j h) ^ 5 = d ^ 2 * j z := by rw [← map_pow, hh, map_mul, hd]
  obtain ⟨δ, hδ, hδ'⟩ := root_discriminant hs h₁
  let L := scale D.t 9
  let v := D.e.val * D.t 9
  have hv : L * v = 2 := by
    have he := D.relation Nat.prime_two 9
    rw [show 2 - 1 = 1 by decide, pow_one, Nat.cast_ofNat] at he
    exact (mul_left_comm L D.e.val (D.t 9)).trans he.symm
  have hL : (2 : S) ∣ L ^ 2 := by
    have h' := D.dvd_t 1
    rw [Nat.cast_ofNat, pow_one] at h'
    exact h'.trans (pow_dvd_pow_of_dvd (scale_dvd D.t 9 (by decide)) _)
  have hA' : IsUnit (algebraMap S A L) := by
    have h := congrArg (algebraMap S A) hv
    rw [map_mul, map_ofNat] at h
    exact isUnit_of_mul_isUnit_left (h.symm ▸ hA)
  have hB' : IsUnit (algebraMap T B (j L)) := by
    have h := congrArg (algebraMap T B) (congrArg j hv)
    rw [map_mul, map_mul, map_ofNat, map_ofNat] at h
    exact isUnit_of_mul_isUnit_left (h.symm ▸ hB)
  obtain ⟨a, C, ha⟩ := D.approx Nat.prime_two (h * z) 9
  obtain ⟨W, hW⟩ := cross hA' hv hh ha
  have ha' : δ ^ 2 = j a ^ 2 + j L ^ 2 * j C := by
    rw [hδ', ← map_mul, ha, map_add, map_mul, map_pow, map_pow]
  obtain ⟨y, hy, hy'⟩ := divide_difference hB' (v := j v)
    (by rw [← map_mul, hv, map_ofNat]) ha'
  rw [hy, ← map_pow] at hδ
  exact remove D j hB b (reduce_trace D j hB hB' hv hb hy' hδ hW
    (small_trace D j hB hh hc ha hL v))

end ScottishTwenty.Wild
end
