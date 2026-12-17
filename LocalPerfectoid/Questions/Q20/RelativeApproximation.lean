module
public import LocalPerfectoid.Questions.Q20.ScaleContract
public import TauCeti.RingTheory.Perfectoid.Integral.Approximation
public import TauCeti.RingTheory.Perfectoid.Pair
import TauCeti.Analysis.Normed.Unbundled.MulRingSeminorm.Smoothing
import TauCeti.Analysis.Normed.Unbundled.MulRingSeminorm.ResidueField
import TauCeti.Analysis.AbsoluteValue.Nonarchimedean

/-! # Relative approximation simultaneously in all power-multiplicative targets -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell
open TauCeti TauCeti.Huber TauCeti.Perfectoid IsUltrametricDist
open scoped NNReal

private theorem attain {R : Type} [NormedCommRing R] [IsUltrametricDist R]
    [Nontrivial R] (hR : IsPowMul (‖·‖ : R → ℝ)) (a : R) :
    ∃ v : Valuation R ℝ≥0, (∀ x, (v x : ℝ) ≤ ‖x‖) ∧ (v a : ℝ) = ‖a‖ := by
  have hn : normRingSeminorm R ≠ 0 :=
    RingSeminorm.ne_zero_iff.mpr ⟨1, show ‖(1 : R)‖ ≠ 0 from norm_ne_zero_iff.mpr one_ne_zero⟩
  obtain ⟨α, hα, he⟩ := RingSeminorm.exists_mulRingSeminorm_le_and_apply_eq
    (ρ := normRingSeminorm R) hR hn a
  have hu : IsNonarchimedean (NormedField.toAbsoluteValue α.ResidueField) := by
    apply AbsoluteValue.isNonarchimedean_of_forall_natCast_le_one
    intro n
    change ‖(n : α.ResidueField)‖ ≤ 1
    rw [← map_natCast α.residueMap, α.norm_residueMap]
    apply (hα _).trans
    change ‖(n : R)‖ ≤ 1
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]
      exact (norm_add_le_max _ _).trans (max_le ih (Scale.norm_one_le hR))
  have : IsUltrametricDist α.ResidueField := isUltrametricDist_of_isNonarchimedean_norm hu
  let v := NormedField.valuation.comap α.residueMap
  have hv (x) : (v x : ℝ) = α x := α.norm_residueMap x
  exact ⟨v, fun x ↦ (hv x).trans_le (hα x), (hv a).trans he⟩

private theorem replace_max {R : Type} [NormedCommRing R] [IsUltrametricDist R]
    {t s : ℝ} (ht : 0 ≤ t) (ht' : t < 1) (x y : R)
    (he : ‖x - y‖ ≤ t * max ‖y‖ s) : ‖x - y‖ ≤ t * max ‖x‖ s := by
  by_cases h : ‖y‖ ≤ max ‖x‖ s
  · exact he.trans (mul_le_mul_of_nonneg_left (max_le h (le_max_right _ _)) ht)
  push Not at h
  have h' := (le_max_left _ _).trans_lt h
  rw [max_eq_left ((le_max_right _ _).trans h.le)] at he
  have hy := he.trans_lt (mul_lt_of_lt_one_left ((norm_nonneg _).trans_lt h') ht')
  have hh := (ultrametric_sub x (x - y)).trans_lt (max_lt h' hy)
  rw [sub_sub_cancel] at hh
  exact (lt_irrefl _ hh).elim

/-- A single exact p-power with arbitrary prescribed depth gives the
relative approximation in every ultrametric power-multiplicative target
on which the integral ring is bounded by one. -/
theorem relative {p : ℕ} [hp : Fact p.Prime] {O : Type} [CommRing O]
    [IsIntegralPerfectoid p O] (d : O) (m n : ℕ) :
    ∃ z : O, ∀ (R : Type) [NormedCommRing R] [IsUltrametricDist R],
      IsPowMul (‖·‖ : R → ℝ) → ∀ f : O →+* R, (∀ x, ‖f x‖ ≤ 1) →
        ‖(p : R)‖ < 1 → ‖f d - (f z) ^ (p ^ n)‖ ≤ ‖(p : R)‖ * max ‖f d‖ (‖(p : R)‖ ^ m) := by
  cases subsingleton_or_nontrivial O with
  | inl h =>
    refine ⟨0, fun R _ _ _ f _ _ ↦ ?_⟩
    rw [Subsingleton.elim d 0, map_zero, zero_pow (pow_ne_zero _ hp.out.ne_zero), sub_zero,
      norm_zero]
    positivity
  | inr h =>
    have : Fact ¬IsUnit (p : O) := ⟨IsIntegralPerfectoid.not_isUnit_natCast⟩
    obtain ⟨z, hz⟩ := IsIntegralPerfectoid.exists_valuation_sub_untilt_le.{0} (p := p) d m
    refine ⟨PreTilt.untilt ((frobeniusEquiv (PreTilt O p) p).symm^[n] z), ?_⟩
    intro R _ _ hR f hf hpr
    rw [← map_pow, PreTilt.untilt_iterate_frobeniusEquiv_symm_pow]
    cases subsingleton_or_nontrivial R with
    | inl h =>
      rw [Subsingleton.elim (f d) (f _), sub_self, norm_zero]
      positivity
    | inr h =>
      apply replace_max (norm_nonneg _) hpr
      obtain ⟨v, hv, hv'⟩ := attain hR (f d - f (PreTilt.untilt z))
      let u := v.comap f
      have huv (x) : (u x : ℝ) ≤ ‖f x‖ := hv (f x)
      have hu (x) : u x ≤ 1 := NNReal.coe_le_coe.mp ((huv x).trans (hf x))
      have hup : (u p : ℝ) ≤ ‖(p : R)‖ := by simpa using huv p
      have hc (a : O) (ha : u a ≠ 0) : ∃ j : ℕ, ∀ b : O, u ((p : O) ^ j * b) < u a := by
        obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (pos_of_ne_zero ha)
          (show u p < 1 from NNReal.coe_lt_coe.mp (hup.trans_lt hpr))
        refine ⟨j, fun b ↦ ?_⟩
        rw [map_mul, map_pow]
        exact (mul_le_of_le_one_right' (hu b)).trans_lt hj
      have hq := NNReal.coe_le_coe.mpr (hz ℝ≥0 u hc hu)
      rw [NNReal.coe_mul, NNReal.coe_max, NNReal.coe_pow] at hq
      have hsub : (u (d - PreTilt.untilt z) : ℝ) = ‖f d - f (PreTilt.untilt z)‖ := by
        change (v (f (d - PreTilt.untilt z)) : ℝ) = _
        rw [map_sub, hv']
      rw [hsub] at hq
      exact hq.trans (mul_le_mul hup
        (max_le_max (huv _) (pow_le_pow_left₀ (NNReal.coe_nonneg _) hup m))
        ((NNReal.coe_nonneg _).trans (le_max_left _ _)) (norm_nonneg _))

end ScottishTwenty.Shell
end
