module
public import LocalPerfectoid.Questions.Q20.WildStep
import Mathlib.Tactic.Ring

/-! # Removing the loss in the wild quadratic step -/

@[expose] public section
namespace ScottishTwenty.Wild
open Kummer Fourier.Deep

variable {S T B : Type} [CommRing S] [CommRing T] [CommRing B] [Algebra T B]
    [IsIntegrallyClosedIn T B] (D : Data 2 S) (j : S →+* T) (hB : IsUnit (2 : B))

omit [IsIntegrallyClosedIn T B] in
lemma scales :
    let v := D.e.val * D.t 9
    let u := v ^ 2 * D.t 10 ^ 3
    let d := D.e.val * D.t 11 ^ 7
    d ^ 2 = u ∧ u * D.t 7 ∣ D.t 6 := by
  have hr : D.t 9 = D.t 10 ^ 2 := (D.roots 9).symm
  have hr' : D.t 11 ^ 2 = D.t 10 := D.roots 10
  have h₁ : D.t 10 ^ 8 = D.t 7 := shift_pow D 7 3
  have h₂ : D.t 10 ^ 16 = D.t 6 := shift_pow D 6 4
  dsimp only
  constructor
  · rw [mul_pow, ← pow_mul, mul_comm 7, pow_mul, hr', hr]
    ring
  refine ⟨(D.e⁻¹).val ^ 2 * D.t 10, ?_⟩
  rw [hr, ← h₁, ← h₂]
  symm
  calc
    _ = (D.e.val * (D.e⁻¹).val) ^ 2 * D.t 10 ^ 16 := by ring
    _ = _ := by rw [D.e.mul_inv, one_pow, one_mul]

include hB in
lemma remove (x : T)
    (h : Good 2 (j (D.t 6)) (j ((D.e.val * D.t 9) ^ 2 * D.t 10 ^ 3) * x)) :
    Good 2 (j (D.t 7)) x := by
  let d := D.e.val * D.t 11 ^ 7
  obtain ⟨hd, hu⟩ := scales D
  have hr := Tame.regular D j (show IsUnit ((2 : ℕ) : B) by simpa using hB) 11
  apply Tame.unscale (B := B) (j d)
  · unfold d
    rw [map_mul, map_mul, map_pow, map_pow]
    exact ((D.e.isUnit.map j).map _).mul (hr.pow 7)
  · unfold d
    rw [← map_pow, hd]
    obtain ⟨y, hy⟩ := h
    exact ⟨y, by rw [← map_mul]; exact (map_dvd _ hu).trans hy⟩

include hB in
lemma small_trace {t c a C h z L : S} (hh : h ^ 5 = (t ^ 2 + 4 * c) * z)
    (hc : (2 : S) ∣ h ^ 4 - D.t 9 * (t ^ 2 + 4 * c))
    (ha : h * z = a ^ 2 + L ^ 2 * C) (hL : (2 : S) ∣ L ^ 2) (v : S) :
    j (D.t 5) ∣ j (v ^ 2 * D.t 10 ^ 3) * j t - j v ^ 2 * j a ^ 2 := by
  have hw : (D.t 10 ^ 3) ^ 2 = D.t 9 ^ 3 := by rw [← pow_mul, mul_comm 3, pow_mul, D.roots]
  have he := map_dvd j (error_pow rfl hh hw hc)
  rw [map_ofNat, map_pow] at he
  have h₁ := root_small D j hB (by decide : 22 ≤ 2 ^ 5) he
  have h₂ : j (D.t 5) ∣ j (h * z - a ^ 2) := by
    rw [ha, add_sub_cancel_left, map_mul]
    have h' := map_dvd j hL
    rw [map_ofNat] at h'
    exact dvd_mul_of_dvd_left ((root_dvd D j 5).trans h') _
  convert dvd_mul_of_dvd_left (dvd_sub h₂ h₁) (j v ^ 2) using 1
  simp only [map_sub, map_mul, map_pow]
  ring

end ScottishTwenty.Wild
end
