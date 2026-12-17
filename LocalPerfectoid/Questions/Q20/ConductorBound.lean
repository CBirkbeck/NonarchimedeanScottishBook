module
public import LocalPerfectoid.Questions.Q20.ConductorSum

/-! # A uniform bound for elements of a radical conductor -/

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

variable [CompleteSpace B] [CompleteSpace E] [IsTateRing B] [IsUltrametricDist E]

include hc hc' hb he in
theorem conductor_bound (hf : Continuous f) (hi : Injective f)
    (h : ∀ x : E, (∀ y, x ^ 2 * y ∈ Set.range f) → ∀ y, x * y ∈ Set.range f) :
    ∃ N, ∀ x : E, (∀ y, x * y ∈ Set.range f) → ‖x‖ ≤ 1 → Cost f c N x := by
  by_contra! hfails
  have hbad (n : ℕ) : ∃ y : E, ‖y‖ ≤ c ^ (3 * n + 1) ∧ Cost f c (n + 1) y ∧
      ∀ b, f b = f π ^ n * y → ¬ ‖b‖ ≤ 1 := by
    obtain ⟨x, hx, hx', hn⟩ := hfails (4 * n + 1)
    exact bad_lift f hc hc' π hb he hi n hx hx'
      (some_cost f hc hc' π hb he hf hi hx) hn
  choose y hy hy' hbad' using hbad
  let e : lp (fun _ : ℕ ↦ E) ∞ := ⟨y, memℓp_infty ⟨1, by
    rintro _ ⟨i, rfl⟩
    exact (hy i).trans (pow_le_one₀ hc.le hc'.le)⟩⟩
  let l : C₀(ℕ, E) →L[E] E := linearCombination E e
  have hr (a : C₀(ℕ, E)) : l a ∈ Set.range f := by
    simpa only [mul_one] using
      h (l a) (square_lift f hc hc' π hb he e hy hy' hf a) 1
  obtain ⟨g, hg, hg'⟩ := closed_graph_c0 f hf hi l.toLinearMap.toAddMonoidHom l.continuous
    (fun b a ↦ l.map_smul (f b) a) hr
  obtain ⟨δ, hδ, hgδ⟩ := Metric.continuousAt_iff.mp (hg.continuousAt (x := 0)) 1 one_pos
  obtain ⟨n, hn⟩ := small_multiple hc hc' ‖(1 : E)‖ hδ
  let a : C₀(ℕ, E) := single n (f π ^ n)
  apply hbad' n (g a)
  · exact (hg' a).trans (linearCombination_single e n (f π ^ n))
  · have ha : dist a 0 < δ := by
      rw [dist_zero_right, norm_single, ← mul_one (f π ^ n), image_bound_pow f π he]
      exact hn
    simpa only [map_zero, dist_zero_right] using (hgδ ha).le

end ScottishTwenty.Ordinary
end
