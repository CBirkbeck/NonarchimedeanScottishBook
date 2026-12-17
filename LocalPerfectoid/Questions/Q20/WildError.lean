module
public import LocalPerfectoid.Questions.Q20.WildDivision
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # A uniform congruence for the square of the divided discriminant -/

@[expose] public section
namespace ScottishTwenty.Wild

variable {S : Type} [CommRing S]

lemma error_pow {f h z t c w u : S} (hf : f = t ^ 2 + 4 * c)
    (hh : h ^ 5 = f * z) (hw : u ^ 2 = w ^ 3) (hc : (2 : S) ∣ h ^ 4 - w * f) :
    (2 : S) ∣ (h * z - u * t) ^ 22 := by
  let G := h * z
  let E := G ^ 2 - w ^ 3 * f
  have hg : f * G = h ^ 6 := by unfold G; rw [mul_left_comm, ← hh]; ring
  have hey : (2 : S) ∣ f ^ 2 * E := by
    convert hc.trans (sub_dvd_pow_sub_pow _ _ 3) using 1
    unfold E
    rw [mul_sub, ← mul_pow, hg]
    ring
  have he : f ∣ E ^ 5 := by
    have hd : f ∣ G ^ 5 := by
      unfold G; rw [mul_pow, hh]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    have hv : f ∣ E - G ^ 2 := by
      unfold E
      rw [sub_right_comm, sub_self, zero_sub]
      exact dvd_neg.mpr (dvd_mul_left _ _)
    have hu : f ∣ (G ^ 2) ^ 5 := by
      rw [← pow_mul, mul_comm 2, pow_mul]
      exact hd.trans (dvd_pow_self _ (by decide : 2 ≠ 0))
    simpa using dvd_add (hv.trans (sub_dvd_pow_sub_pow _ _ 5)) hu
  have he' : (2 : S) ∣ E ^ 11 := by
    rw [show 11 = 5 * 2 + 1 by decide, pow_succ, pow_mul]
    exact hey.trans (mul_dvd_mul (pow_dvd_pow_of_dvd he _) (dvd_refl _))
  have hu : (2 : S) ∣ (G - u * t) ^ 2 - E := by
    refine ⟨u ^ 2 * (t ^ 2 + 2 * c) - G * u * t, ?_⟩
    unfold E
    rw [← hw, hf]
    ring
  change (2 : S) ∣ (G - u * t) ^ (2 * 11)
  rw [pow_mul]
  simpa using dvd_add (hu.trans (sub_dvd_pow_sub_pow _ _ 11)) he'

lemma norm_relation {b t c a y v u L C H : S} (hb : b ^ 2 = t * b + c)
    (hv : L * v = 2) (hy : y ^ 2 + v * a * y = C)
    (hd : (2 * b - t) * (a + L * y) = H) {W : S} (hw : L * W = H + t * a)
    (hl : IsRegular L) :
    (u * b + v * a * y) ^ 2 - (u * t - v ^ 2 * a ^ 2) * (u * b + v * a * y) =
      u ^ 2 * c + (v * a) ^ 2 * C + u * v * a * W := by
  have he : 2 * b * y + v * a * b - t * y = W := by
    apply hl.left
    linear_combination hd - hw + a * b * hv
  linear_combination u ^ 2 * hb + (v * a) ^ 2 * hy + u * v * a * he

end ScottishTwenty.Wild
end
