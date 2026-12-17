module
public import LocalPerfectoid.Questions.Q20.ConductorCost

/-! # Testing failure of the uniform conductor bound by small products -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordinary
open Filter Topology Function TauCeti TauCeti.Huber Shell ZeroAtInftyContinuousMap
open scoped ZeroAtInfty ENNReal
set_option linter.unusedSectionVars false

variable {B E : Type} [NormedCommRing B] [NormedCommRing E] (f : B →+* E)
    {c : ℝ} (hc : 0 < c) (hc' : c < 1) (π : Bˣ)
    (hb : ∀ b : B, ‖(π : B) * b‖ = c * ‖b‖)
    (he : ∀ z : E, ‖f π * z‖ = c * ‖z‖)

include hc hc' hb he in
/-- Consequences of the least lifting exponent, rescaled with a large margin. -/
theorem bad_lift (hi : Injective f) (n : ℕ) {x : E}
    (hx : ∀ z, x * z ∈ Set.range f) (hx' : ‖x‖ ≤ 1)
    (hs : ∃ m, Cost f c m x) (hn : ¬Cost f c (4 * n + 1) x) :
    ∃ y : E, ‖y‖ ≤ c ^ (3 * n + 1) ∧ Cost f c (n + 1) y ∧
      ∀ b, f b = f π ^ n * y → ¬ ‖b‖ ≤ 1 := by
  classical
  have hn' : 4 * n + 1 < Nat.find hs := by
    by_contra! h
    exact hn (Cost.mono f hc hc' (Nat.find_spec hs) h)
  let l := Nat.find hs - (n + 1)
  have hl : l + n + 1 = Nat.find hs := by dsimp [l]; omega
  have hcost : Cost f c (l + n + 1) x := hl.symm ▸ Nat.find_spec hs
  have hbad : ¬ Cost f c (l + n) x := Nat.find_min hs (by omega)
  unfold Cost at hbad
  push Not at hbad
  obtain ⟨z, hz, hbad⟩ := hbad
  refine ⟨f π ^ l * (x * z), ?_, ?_, ?_⟩
  · rw [image_bound_pow f π he]
    exact (mul_le_of_le_one_right (pow_pos hc l).le
      ((norm_mul_le x z).trans ((mul_le_of_le_one_right (norm_nonneg _) hz).trans hx'))).trans
        (pow_le_pow_of_le_one hc.le hc'.le (by dsimp [l]; omega))
  · intro t ht
    obtain ⟨a, ha, ha'⟩ := hcost (z * t) ((norm_mul_le z t).trans
      ((mul_le_of_le_one_right (norm_nonneg _) ht).trans hz))
    refine ⟨(π : B) ^ l * a, by rw [map_mul, map_pow, ha]; ring, ?_⟩
    rw [mul_bound_pow π hb, ← mul_assoc, ← pow_add, show n + 1 + l = l + n + 1 by omega]
    exact ha'
  · intro b hb' hsmall
    obtain ⟨a, ha⟩ := hx z
    have eq : b = (π : B) ^ (l + n) * a := hi (by rw [hb', map_mul, map_pow, ha, pow_add]; ring)
    rw [eq, mul_bound_pow π hb] at hsmall
    exact (hbad a ha).not_ge hsmall

include hc hc' hb he in
theorem product_lift_le {i j : ℕ} (hij : i ≤ j) {x y : E}
    (hx : Cost f c (i + 1) x) (hy : ‖y‖ ≤ c ^ (3 * j + 1)) {z : E} (hz : ‖z‖ ≤ 1) :
    ∃ b, f b = x * y * z ∧ ‖b‖ ≤ c ^ i * c ^ j := by
  obtain ⟨u, hu, hu'⟩ := unscale f hc π he (3 * j + 1)
    ((norm_mul_le y z).trans ((mul_le_of_le_one_right (norm_nonneg _) hz).trans hy))
  obtain ⟨a, ha, ha'⟩ := hx u hu'
  refine ⟨(π : B) ^ (3 * j + 1) * a, ?_, ?_⟩
  · rw [map_mul, map_pow, ha, mul_left_comm, hu, mul_assoc]
  · rw [mul_bound_pow π hb, ← pow_add]
    calc
      _ ≤ c ^ (i + j + (i + 1)) * ‖a‖ := mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one hc.le hc'.le (by omega)) (norm_nonneg _)
      _ ≤ c ^ (i + j) := by
        rw [pow_add _ (i + j), mul_assoc]
        exact mul_le_of_le_one_right (pow_pos hc _).le ha'

end ScottishTwenty.Ordinary
end
