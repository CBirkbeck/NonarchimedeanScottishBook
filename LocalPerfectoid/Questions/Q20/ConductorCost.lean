module
public import LocalPerfectoid.Questions.Q20.ShellNorm
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.LinearCombination
public import LocalPerfectoid.Questions.Q20.GraphLift

/-! # Lifting products through a continuous Tate ring inclusion -/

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

/-- All products by elements of the unit ball lift with the indicated bound. -/
def Cost (r : ℝ) (n : ℕ) (x : E) : Prop :=
  ∀ z : E, ‖z‖ ≤ 1 → ∃ b, f b = x * z ∧ r ^ n * ‖b‖ ≤ 1

section
include hb in
theorem mul_bound_pow (k : ℕ) (b : B) : ‖(π : B) ^ k * b‖ = c ^ k * ‖b‖ := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, hb, ih, pow_succ', mul_assoc]

include he in
theorem image_bound_pow (k : ℕ) (x : E) : ‖f π ^ k * x‖ = c ^ k * ‖x‖ := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, he, ih, pow_succ', mul_assoc]

include he hc in
theorem unscale (k : ℕ) {x : E} (hx : ‖x‖ ≤ c ^ k) :
    ∃ y : E, f π ^ k * y = x ∧ ‖y‖ ≤ 1 := by
  let u := (Units.map f.toMonoidHom π) ^ k
  have hu : f π ^ k * ((↑u⁻¹ : E) * x) = x := by
    rw [← mul_assoc, show f π ^ k = (u : E) from by simp [u],
      Units.mul_inv, one_mul]
  refine ⟨_, hu, le_of_mul_le_mul_left ?_ (pow_pos hc k)⟩
  rwa [← image_bound_pow f π he, hu, mul_one]

include hc hc' in
theorem small_multiple (x : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ n : ℕ, c ^ n * x < δ := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hδ (show 0 < max x 1 by grind)) hc'
  exact ⟨n, lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_max_left _ _) (pow_pos hc n).le)
    ((lt_div_iff₀ (by grind : 0 < max x 1)).mp hn)⟩

include hc hc' in
theorem Cost.mono {m n : ℕ} {x : E} (h : Cost f c m x) (hm : m ≤ n) : Cost f c n x := by
  intro z hz
  obtain ⟨b, hb, hb'⟩ := h z hz
  exact ⟨b, hb, (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hc.le hc'.le hm) (norm_nonneg _)).trans hb'⟩

variable [IsTateRing B] [CompleteSpace B] [CompleteSpace E]
include he hb hc hc' in
theorem some_cost (hf : Continuous f) (hi : Injective f)
    {x : E} (hx : ∀ y, x * y ∈ Set.range f) : ∃ n, Cost f c n x := by
  obtain ⟨g, hg, hg'⟩ := closed_graph_ring f hf hi (AddMonoidHom.mulLeft x)
    (continuous_const.mul continuous_id) (fun b y ↦ mul_left_comm x (f b) y) hx
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp (hg.continuousAt (x := 0)) 1 one_pos
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ hc'
  refine ⟨n, fun z hz ↦ ⟨g z, hg' z, ?_⟩⟩
  have eq : (π : B) ^ n * g z = g (f π ^ n * z) := by
    apply hi
    rw [map_mul, map_pow, hg', hg']
    exact mul_left_comm _ _ _
  have hpos := (pow_pos hc n).le
  rw [← mul_bound_pow π hb, eq]
  have hdist : dist (f π ^ n * z) 0 < δ := by
    rw [dist_zero_right, image_bound_pow f π he]
    exact lt_of_le_of_lt (mul_le_of_le_one_right hpos hz) hn
  simpa only [map_zero, dist_zero_right] using (h hdist).le
end

end ScottishTwenty.Ordinary
end
