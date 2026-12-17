module

public import LocalPerfectoid.Questions.Q02.TwoNorm

/-!
# The two estimates on the completed annulus

The outer weights can be unbounded. In the proof of injectivity the
second polynomial approximation depends on the individual coefficient.
No continuity from the inner norm to the outer norm is asserted.
-/

@[expose] public section
noncomputable section
namespace ScottishBook.Question02.Toric.Boundary
open Carry IsUltrametricDist
variable {K R I : Type} [NontriviallyNormedField K] [NormedCommRing R]
    [NormedAlgebra K R] [AddCommMonoid I] (E : Boundary K R I)

theorem approx (x : E.ring) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : I →₀ K, ‖x.val - E.eval a‖ < ε := by
  obtain ⟨y, hy, h⟩ := Metric.mem_closure_iff.mp
    (show x.val ∈ closure (E.polynomials : Set (R × R)) from x.property) ε hε
  obtain ⟨a, rfl⟩ := hy
  exact ⟨a, by rwa [← dist_eq_norm]⟩

variable [IsUltrametricDist R]

theorem injective [IsUltrametricDist K] : Function.Injective E.g := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have h0 : x.val.1 = 0 := hx
  refine Subtype.ext (Prod.ext h0 ?_)
  change x.val.2 = 0
  apply norm_le_zero_iff.mp
  apply le_of_forall_pos_le_add
  intro ε hε
  rw [zero_add]
  obtain ⟨a, ha⟩ := E.approx x hε
  have h₂ : ‖x.val.2 - (E.eval a).2‖ ≤ ε := (le_max_right _ _).trans ha.le
  suffices h : ‖(E.eval a).2‖ ≤ ε by
    simpa only [sub_zero] using triangle h₂ (show ‖(E.eval a).2 - 0‖ ≤ ε by rwa [sub_zero])
  rw [E.eval_snd]
  apply norm_sum_le_of_forall_le_of_nonneg hε.le
  intro i _
  rw [norm_smul, E.norm, mul_one]
  obtain ⟨b, hb⟩ := E.approx x (lt_min hε
    (div_pos hε (show 0 < ‖E.weight i‖ + 1 by positivity)))
  have hh := hb.trans_le (min_le_left _ _)
  have hk := hb.trans_le (min_le_right _ _)
  have hb₂ : ‖x.val.2 - (E.eval b).2‖ ≤ ε := (le_max_right _ _).trans hh.le
  have hb₁ : ‖x.val.1 - (E.eval b).1‖ < ε / (‖E.weight i‖ + 1) :=
    (le_max_left _ _).trans_lt hk
  rw [h0, zero_sub, norm_neg] at hb₁
  have hbi : ‖b i * E.weight i‖ ≤ ε := by
    rw [norm_mul]
    apply (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)).trans
    exact ((lt_div_iff₀ (by positivity)).mp ((E.fst_bound b i).trans_lt hb₁)).le
  have hdiff := E.snd_bound (a - b) i
  rw [Finsupp.sub_apply, sub_mul, map_sub, Prod.snd_sub] at hdiff
  have hd := hdiff.trans (triangle (y := x.val.2) (by rwa [norm_sub_rev]) hb₂)
  simpa only [sub_zero] using triangle hd (show ‖b i * E.weight i - 0‖ ≤ ε by rwa [sub_zero])

theorem family (s : I → K) (hn : ∀ i, ‖s i‖ * ‖E.gen i‖ = 1) :
    letI := E.alg
    GaussFamily K (fun i ↦ s i • E.gen i) := by
  let := E.alg
  intro x ε hε
  by_cases h : ‖x‖ ≤ ε
  · exact ⟨∅, fun _ ↦ 0, by simp, by simpa using h⟩
  obtain ⟨a, ha⟩ := E.approx x hε
  let := ultra_prod (B := R) (C := R)
  have he : ‖E.eval a‖ = ‖x‖ := by
    apply equal_norm (y := x.val)
    rw [norm_sub_rev]
    exact ha.trans (lt_of_not_ge h)
  have hne (i : I) : s i ≠ 0 := by
    intro h0
    have hi := hn i
    rw [h0, norm_zero, zero_mul] at hi
    exact zero_ne_one hi
  refine ⟨a.support, fun i ↦ a i / s i, ?_, ?_⟩
  · intro i _
    rw [← he, norm_div]
    have hi := hn i
    have h₁ : ‖a i‖ ≤ ‖E.eval a‖ := (E.fst_bound a i).trans (le_max_left _ _)
    have h₂ : ‖a i‖ * ‖E.weight i‖ ≤ ‖E.eval a‖ := by
      rw [← norm_mul]
      exact (E.snd_bound a i).trans (le_max_right _ _)
    rw [div_eq_mul_inv, show ‖s i‖⁻¹ = ‖E.gen i‖ from
      inv_eq_of_mul_eq_one_right hi, E.norm_eq, E.g_gen, E.norm, E.outer_gen,
      mul_max_of_nonneg _ _ (norm_nonneg _), mul_one]
    exact max_le h₁ h₂
  · have hv : ∀ i, (a i / s i) • s i • E.gen i = a i • E.gen i :=
      fun i ↦ by rw [← mul_smul, div_mul_cancel₀ _ (hne i)]
    simp_rw [hv]
    have hv' : ((∑ i ∈ a.support, a i • E.gen i : E.ring) : R × R) = E.eval a := by
      rw [← E.ring.subtype_apply, map_sum, eval, Finsupp.linearCombination_apply, Finsupp.sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Algebra.smul_def, Algebra.smul_def]
      rfl
    rw [← hv'] at ha
    exact ha.le

end ScottishBook.Question02.Toric.Boundary
end
end
