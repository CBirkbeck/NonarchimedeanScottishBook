module
public import LocalPerfectoid.Questions.Q20.ConductorPairs

/-! # Lifting a square as a convergent double sum -/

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

variable [CompleteSpace E] [CompleteSpace B] [IsUltrametricDist E]
    (e : lp (fun _ : ℕ ↦ E) ∞)
    (hsmall : ∀ n, ‖e n‖ ≤ c ^ (3 * n + 1))
    (hcost : ∀ n, Cost f c (n + 1) (e n))

omit [CompleteSpace E] [CompleteSpace B] [IsUltrametricDist E] in
include hc hc' hb he hsmall hcost in
theorem product_lift (i j : ℕ) {z : E} (hz : ‖z‖ ≤ 1) :
    ∃ b, f b = e i * e j * z ∧ ‖b‖ ≤ c ^ i * c ^ j := by
  rcases le_total i j with h | h
  · exact product_lift_le f hc hc' π hb he h (hcost i) (hsmall j) hz
  · rw [mul_comm (e i), mul_comm (c ^ i)]
    exact product_lift_le f hc hc' π hb he h (hcost j) (hsmall i) hz

include hc hc' hb he hsmall hcost in
theorem square_lift (hf : Continuous f) (a : C₀(ℕ, E)) (z : E) :
    (linearCombination E e a) ^ 2 * z ∈ Set.range f := by
  obtain ⟨k, hk⟩ := small_multiple hc hc' (‖a‖ * ‖a‖ * ‖z‖) one_pos
  have hv (v : ℕ × ℕ) : ∃ b, f b = (a v.1 • e v.1) * (a v.2 • e v.2) * (f π ^ k * z) ∧
      ‖b‖ ≤ c ^ v.1 * c ^ v.2 := by
    have h : ‖f π ^ k * (a v.1 * a v.2 * z)‖ ≤ 1 := by
      rw [image_bound_pow f π he]
      refine LE.le.trans ?_ hk.le
      gcongr
      refine (norm_mul_le _ _).trans ?_
      gcongr
      exact (norm_mul_le _ _).trans (mul_le_mul (norm_coe_le_norm a _) (norm_coe_le_norm a _)
        (norm_nonneg _) (norm_nonneg _))
    obtain ⟨b, hb', hb''⟩ := product_lift f hc hc' π hb he e hsmall hcost v.1 v.2 h
    exact ⟨b, by rw [hb', smul_eq_mul, smul_eq_mul]; ring, hb''⟩
  choose b h₁ h₂ using hv
  have hsum := summable_geometric_of_lt_one hc.le hc'
  have hnonneg : 0 ≤ fun n : ℕ ↦ c ^ n := fun n ↦ (pow_pos hc n).le
  have hl : Summable b := (hsum.mul_of_nonneg hsum hnonneg hnonneg).of_norm_bounded h₂
  have hco : Summable (fun i ↦ ‖a i • e i‖) := by
    apply (hsum.mul_left ‖a‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    intro i
    rw [smul_eq_mul]
    exact (norm_mul_le _ _).trans (mul_le_mul (norm_coe_le_norm a _)
      ((hsmall i).trans (pow_le_pow_of_le_one hc.le hc'.le (by omega)))
      (norm_nonneg _) (norm_nonneg _))
  have hs := hasSum_linearCombination e a
  have ht := (hs.mul hs (hco.mul_norm hco).of_norm).mul_right (f π ^ k * z)
  have ht' := hl.hasSum.map f hf
  have eq := ht'.unique (ht.congr_fun h₁)
  refine ⟨(↑(π ^ k)⁻¹ : B) * (∑' v, b v), ?_⟩
  rw [map_mul, eq, ← sq, mul_left_comm]
  have hu : f (↑(π ^ k)⁻¹ : B) * f π ^ k = 1 := by
    rw [← map_pow f, ← map_mul, show (π : B) ^ k = (↑(π ^ k) : B) by simp, Units.inv_mul, map_one]
  rw [← mul_assoc (f _), hu, one_mul]

end ScottishTwenty.Ordinary
end
