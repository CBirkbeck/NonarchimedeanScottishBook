module
public import LocalPerfectoid.Questions.Q20.TameAction
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Division of a difference at residue characteristic two -/

@[expose] public section
namespace ScottishTwenty.Wild
open Polynomial

variable {T B : Type} [CommRing T] [CommRing B] [Algebra T B] [IsIntegrallyClosedIn T B]
local notation "j" => algebraMap T B

/-- If two squares agree modulo the square of a divisor of two, their
roots agree modulo that divisor. -/
lemma divide_difference {L v x a c : T} (hu : IsUnit (j L)) (hv : L * v = 2)
    (he : x ^ 2 = a ^ 2 + L ^ 2 * c) :
    ∃ y : T, x = a + L * y ∧ y ^ 2 + v * a * y = c := by
  obtain ⟨b, hb⟩ := hu.dvd (a := j (x - a))
  have hc : b ^ 2 + j (v * a) * b = j c := by
    apply (hu.pow 2).mul_right_inj.mp
    have h := congrArg j he
    have h' := congrArg j hv
    simp only [map_add, map_mul, map_pow, map_ofNat] at h h'
    rw [map_sub] at hb
    rw [map_mul, mul_add, ← mul_pow, ← hb]
    rw [show j L ^ 2 * (j v * j a * b) = j L * j v * j a * (j L * b) by ring, h', ← hb]
    linear_combination h
  have hi : IsIntegral T b := by
    refine ⟨X ^ 2 - (C c - C (v * a) * X), monic_X_pow_sub
      (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr ?_)), ?_⟩
    · exact (natDegree_sub_le ..).trans_lt (max_lt
        (by simp) ((natDegree_C_mul_le _ _).trans_lt (natDegree_X_le.trans_lt (by decide))))
    · rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_sub, eval₂_C, eval₂_mul, eval₂_C, eval₂_X]
      linear_combination hc
  obtain ⟨z, hz⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral hi
  have inj := (isIntegrallyClosedIn_iff.mp (inferInstance : IsIntegrallyClosedIn T B)).1
  refine ⟨z, inj ?_, inj ?_⟩
  · rw [map_add, map_mul, hz, ← hb, map_sub, add_sub_cancel]
  · rw [map_add, map_mul, map_pow, hz, hc]

omit [Algebra T B] [IsIntegrallyClosedIn T B] in
lemma root_discriminant [IsReduced T] (hs : SwanSeminormal T) {h x z : T}
    (he : h ^ 5 = x ^ 2 * z) : ∃ δ : T, x * δ = h ^ 3 ∧ δ ^ 2 = h * z := by
  have hd : (h ^ 3) ^ 5 = x ^ (5 + 1) * z ^ 3 := by rw [← pow_mul, mul_comm 3, pow_mul, he]; ring
  obtain ⟨δ, hδ, hδ'⟩ := hs.divide (by decide : 0 < 5) hd
  refine ⟨δ, hδ, ?_⟩
  have ha : x ^ 2 * (δ ^ 2 - h * z) = 0 := by
    rw [mul_sub, ← mul_pow, hδ, show x ^ 2 * (h * z) = h * (x ^ 2 * z) by ring, ← he]
    ring
  let w := δ ^ 2 - h * z
  have hx : x * w = 0 := IsReduced.eq_zero _ ⟨2, by
    rw [mul_pow, sq w, ← mul_assoc, show x ^ 2 * w = 0 from ha, zero_mul]⟩
  have ht : δ * w = 0 := IsReduced.eq_zero _ ⟨5, by
    rw [mul_pow, hδ', pow_succ' w 4, show x * z ^ 3 * (w * w ^ 4) = x * w * (z ^ 3 * w ^ 4) by
      ring, hx, zero_mul]⟩
  have hu : h * w = 0 := IsReduced.eq_zero _ ⟨5, by
    rw [mul_pow, he, pow_succ' w 4, show x ^ 2 * z * (w * w ^ 4) = x * w * (x * z * w ^ 4) by
      ring, hx, zero_mul]⟩
  apply sub_eq_zero.mp
  refine IsReduced.eq_zero w ⟨2, ?_⟩
  rw [sq]
  change (δ ^ 2 - h * z) * w = _
  rw [sub_mul, sq, mul_assoc, ht, mul_zero, mul_right_comm, hu, zero_mul, sub_self]

end ScottishTwenty.Wild
end
