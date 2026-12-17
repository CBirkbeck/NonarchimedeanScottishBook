module
public import LocalPerfectoid.Questions.Q15.ResidueBalls
import Mathlib.Tactic.Linarith

/-! # A sequence of factors from a missing intersection in the completion -/

@[expose] public section
noncomputable section
namespace ScottishFifteen
open TauCeti UniformSpace IsUltrametricDist Filter Topology

variable {K V : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CommRing V] (ι : V →+* K)

theorem geometric_obstruction (p : ℕ) (hi : Function.Injective ι)
    (hv : ∀ x : K, ‖x‖ ≤ 1 ↔ ∃ v, ι v = x)
    (hd : ∀ x y, x ∣ y ↔ ‖ι y‖ ≤ ‖ι x‖)
    (hK : ∀ r : ℝ, 0 < r → ∃ x : K, ‖x‖ = r)
    (h : ¬ SphericallyCompleteSpace (Completion K)) : Nonempty (Obstruction p V) := by
  let q := ((p : ℝ) + 2)⁻¹
  have hq : 0 < q := by dsimp [q]; positivity
  have h1 : q < 1 := inv_lt_one_of_one_lt₀ (by linarith [(Nat.cast_nonneg (α := ℝ) p)])
  have hp : (p : ℝ) * q < 1 := by
    dsimp [q]
    rw [← div_eq_mul_inv]
    exact (div_lt_one (by positivity)).mpr (by linarith)
  let D := (1 - q)⁻¹
  let E := (p : ℝ) * (1 - p * q)⁻¹
  let r := fun i : ℕ ↦ Real.exp (q ^ i - D)
  obtain ⟨h0, hr, hl⟩ := geometric_radii hq h1
  obtain ⟨y, _, hy, he⟩ := empty_balls K hK h r _ (Real.exp_pos (-D)) h0 hr hl
  have realize (e : ℝ) (he : 0 ≤ e) : ∃ z : V, ‖ι z‖ = Real.exp (-e) ∧ z ≠ 0 := by
    obtain ⟨x, hx⟩ := hK _ (Real.exp_pos (-e))
    obtain ⟨z, rfl⟩ := (hv x).mp (hx.trans_le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr he)))
    refine ⟨z, hx, fun hz ↦ (Real.exp_pos (-e)).ne ?_⟩
    rw [← hx, hz, map_zero, norm_zero]
  obtain ⟨c, hc, hc'⟩ := realize D (inv_nonneg.mpr (sub_nonneg.mpr h1.le))
  obtain ⟨b, hb, hb'⟩ := realize E
    (mul_nonneg (Nat.cast_nonneg _) (inv_nonneg.mpr (sub_nonneg.mpr hp.le)))
  choose u hu using fun i ↦ (hv (y (i + 1) - y i)).mp
    ((hy i).trans_le ((hr.antitone (Nat.zero_le i)).trans h0.le))
  have hu' (i) : ι (u i) ≠ 0 :=
    norm_pos_iff.mp (by rw [hu, hy]; exact Real.exp_pos _)
  have hn (i) : ‖ι c / ι (u i)‖ = Real.exp (-(q ^ i)) := by
    rw [norm_div, hc, hu, hy]
    dsimp [r]
    rw [← Real.exp_sub]
    congr 1
    ring
  choose a ha using fun i ↦ (hv (ι c / ι (u i))).mp
    ((hn i).trans_le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (pow_nonneg hq.le _))))
  have ha' (i) : ‖ι (a i)‖ = Real.exp (-(q ^ i)) := (congrArg norm (ha i)).trans (hn i)
  have hsum := hasSum_geometric_of_lt_one hq.le h1
  refine ⟨⟨a, b, c, u, ?_, hb', hc', ?_, ?_, ?_, lcm_of_weights ι a hd ha' hsum hc,
    weighted_lcm ι a hd hq.le hp ha' hb,
    no_common_residue ι hd hr hl y hy he u a hu (norm_product_limit ι a ha' hsum)⟩⟩
  · intro i hz
    have hpos := Real.exp_pos (-(q ^ i))
    rw [← ha', hz, map_zero, norm_zero] at hpos
    exact lt_irrefl _ hpos
  · intro i j hij
    have hs : StrictAnti (fun n : ℕ ↦ q ^ n) := strictAnti_nat_of_succ_lt fun n ↦ by
      rw [pow_succ]
      exact mul_lt_of_lt_one_right (pow_pos hq n) h1
    have hlt : q ^ j < q ^ i := hs hij
    have hlt' : ‖ι (a i)‖ < ‖ι (a j)‖ := by
      rw [ha', ha']
      exact Real.exp_strictMono (neg_lt_neg hlt)
    exact ⟨(hd _ _).mpr hlt'.le, fun h ↦ hlt'.not_ge ((hd _ _).mp h)⟩
  · intro i
    have hlt : ‖ι (a i)‖ < 1 := (ha' i).trans_lt
      (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (pow_pos hq _)))
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (Real.exp_pos (-E)) hlt
    exact ⟨k, (hd _ _).mpr (by rw [map_pow, norm_pow, hb]; exact hk.le)⟩
  · intro i
    apply hi
    rw [map_mul, ha, div_mul_cancel₀ _ (hu' i)]

end ScottishFifteen
end
