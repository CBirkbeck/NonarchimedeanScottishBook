module
public import LocalPerfectoid.Questions.Q20.WildGood
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Reducing a quadratic integral element to one with small trace -/

@[expose] public section
namespace ScottishTwenty.Wild
open Kummer

variable {S T A B : Type} [CommRing S] [CommRing T] [CommRing A] [CommRing B]
    [Algebra S A] [IsIntegrallyClosedIn S A] [Algebra T B] [IsIntegrallyClosedIn T B]
    (D : Data 2 S) (j : S →+* T) (hB : IsUnit (2 : B))

private lemma regular_of_unit {L : T} (hL : IsUnit (algebraMap T B L)) : IsRegular L := by
  have h : IsLeftRegular L := by
    intro x y he
    apply (isIntegrallyClosedIn_iff.mp (inferInstance : IsIntegrallyClosedIn T B)).1
    apply hL.mul_right_inj.mp
    change L * x = L * y at he
    rw [← map_mul, ← map_mul, he]
  exact ⟨h, fun x y he ↦ h (by simpa only [mul_comm L] using he)⟩

include hB in
lemma reduce_trace {t c v u a C W H L : S} {b y : T}
    (hL : IsUnit (algebraMap T B (j L))) (hv : L * v = 2)
    (hb : b ^ 2 = j t * b + j c) (hy : y ^ 2 + j v * j a * y = j C)
    (hd : (2 * b - j t) * (j a + j L * y) = j H) (hw : L * W = H + t * a)
    (he : j (D.t 5) ∣ j u * j t - j v ^ 2 * j a ^ 2) :
    Good 2 (j (D.t 6)) (j u * b) := by
  have h₁ : j L * j v = 2 := by rw [← map_mul, hv, map_ofNat]
  have h₂ : j L * j W = j H + j t * j a := by rw [← map_mul, hw, map_add, map_mul]
  have hz := norm_relation (u := j u) hb h₁ hy hd h₂ (regular_of_unit hL)
  let z := j u * b + j v * j a * y
  let N := u ^ 2 * c + (v * a) ^ 2 * C + u * v * a * W
  have hn : j (D.t 5) ∣ z ^ 2 - j N := by
    unfold N z
    simp only [map_add, map_mul, map_pow]
    rw [← hz, sub_sub_cancel]
    exact dvd_mul_of_dvd_left he _
  have hgood := approx_good D j hB z N hn
  have hc := base_good D j 6 (-C)
  have hh := Good.add Nat.prime_two (root_dvd D j 6) hgood hc
  have h₃ : Good 2 (j (D.t 6)) (y ^ 2) := ⟨y, by rw [sub_self]; exact dvd_zero _⟩
  convert Good.add Nat.prime_two (root_dvd D j 6) hh h₃ using 1
  unfold z
  rw [map_neg]
  linear_combination -hy

omit [Algebra T B] [IsIntegrallyClosedIn T B] in
lemma cross {t c L v a C h z : S} (hu : IsUnit (algebraMap S A L)) (hv : L * v = 2)
    (hh : h ^ 5 = (t ^ 2 + 4 * c) * z) (ha : h * z = a ^ 2 + L ^ 2 * C) :
    ∃ W : S, L * W = h ^ 3 + t * a := by
  have he : (h ^ 3) ^ 2 = (-(t * a)) ^ 2 + L ^ 2 * (t ^ 2 * C + v ^ 2 * c * (h * z)) := by
    calc
      _ = (t ^ 2 + 4 * c) * (h * z) := by rw [show (h ^ 3) ^ 2 = h * h ^ 5 by ring, hh]; ring
      _ = _ := by
        rw [show L ^ 2 * (t ^ 2 * C + v ^ 2 * c * (h * z)) = t ^ 2 * (L ^ 2 * C) + (L * v) ^ 2 * c *
          (h * z) by ring, hv]
        linear_combination t ^ 2 * ha
  obtain ⟨W, hW, _⟩ := divide_difference hu hv he
  exact ⟨W, by rw [hW]; ring⟩

end ScottishTwenty.Wild
end
