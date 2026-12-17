module

public import LocalPerfectoid.Questions.Q25.TwentyFivePoint
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.FractionField
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Polynomial

/-! # Norms and polynomial approximations in the completed Gauss field -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Stable

open TauCeti TauCeti.MvPowerSeries
open _root_.MvPowerSeries IsUltrametricDist UniformSpace

variable {C : Type} [NontriviallyNormedField C] [IsUltrametricDist C]
    (n : ℕ)

local notation "T" => IsRestricted.subring (R := C) (fun _ : Fin n ↦ 1)
local notation "G" => GaussFractionField (Fin n) C (fun _ ↦ 1)
local notation "F" => Completion G

/-- Every norm in the completed Gauss field is already a scalar norm. -/
theorem gauss_scalar (x : F) : ∃ a : C, ‖a‖ = ‖x‖ := by
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx]⟩
  obtain ⟨y, hy⟩ := Completion.denseRange_coe.exists_dist_lt x (norm_pos_iff.mpr hx)
  change dist x (y : F) < ‖x‖ at hy
  rw [dist_eq_norm_sub, sub_eq_add_neg] at hy
  have H := norm_eq_of_add_norm_lt_max (hy.trans_le (le_max_left _ _))
  rw [norm_neg, Completion.norm_coe] at H
  obtain ⟨a, b, _, he⟩ := IsFractionRing.div_surjective T y
  obtain ⟨i, hi⟩ := _root_.MvPowerSeries.exists_norm_coeff_eq_norm a
  obtain ⟨j, hj⟩ := _root_.MvPowerSeries.exists_norm_coeff_eq_norm b
  refine ⟨coeff i a.val / coeff j b.val, ?_⟩
  rw [H, ← he, norm_div, norm_div, hi, hj, norm_algebraMap_gaussFractionField,
    norm_algebraMap_gaussFractionField]

/-- Rational functions are dense, with polynomial denominators of norm exactly one. -/
theorem gauss_field :
    ∃ φ : MvPolynomial (Fin n) C →+* F, (∀ f d, ‖f.coeff d‖ ≤ ‖φ f‖) ∧
      (∀ f, ∃ d, ‖f.coeff d‖ = ‖φ f‖) ∧
      (∀ (x : F) (ε : ℝ), 0 < ε → ∃ d a : MvPolynomial (Fin n) C,
        ‖φ d‖ = 1 ∧ ‖φ d * x - φ a‖ ≤ ε) := by
  let j := polynomialToRestricted (R := C) (fun _ : Fin n ↦ 1)
  let g := (Completion.coeRingHom : G →+* F).comp (algebraMap T G)
  let φ := g.comp j.toRingHom
  have hg (x : T) : ‖g x‖ = ‖x‖ := by
    change ‖((algebraMap T G x : G) : F)‖ = _
    rw [Completion.norm_coe, norm_algebraMap_gaussFractionField]
  have hφ (f) : ‖φ f‖ = ‖j f‖ := hg _
  refine ⟨φ, fun f d ↦ ?_, fun f ↦ ?_, fun x ε hε ↦ ?_⟩
  · rw [hφ]
    simpa only [j, coe_polynomialToRestricted, MvPolynomial.coeff_coe] using
      _root_.MvPowerSeries.norm_coeff_le_norm (j f) d
  · rw [hφ]
    simpa only [j, coe_polynomialToRestricted, MvPolynomial.coeff_coe] using
      _root_.MvPowerSeries.exists_norm_coeff_eq_norm (j f)
  obtain ⟨y, hy⟩ := Completion.denseRange_coe.exists_dist_lt x hε
  change dist x (y : F) < ε at hy
  obtain ⟨a, b, hb, he⟩ := IsFractionRing.div_surjective T y
  obtain ⟨u, hu⟩ := Disc.normalize_denominator b (nonZeroDivisors.ne_zero hb)
  have he' : g (u * b) * (y : F) = g (u * a) := by
    have hb' := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := G) hb
    change (↑(algebraMap T G (u * b)) : F) * ↑y = ↑(algebraMap T G (u * a))
    rw [← Completion.coe_mul, map_mul, map_mul, mul_assoc, mul_comm (algebraMap T G b),
      ← (div_eq_iff hb').mp he]
  obtain ⟨d, hd⟩ := denseRange_polynomialToRestricted.exists_dist_lt (u * b)
    (lt_min zero_lt_one (div_pos hε (show 0 < ‖x‖ + 1 by positivity)))
  obtain ⟨v, hv⟩ := denseRange_polynomialToRestricted.exists_dist_lt (u * a) hε
  change dist (u * b) (j d) < _ at hd
  change dist (u * a) (j v) < _ at hv
  rw [dist_eq_norm_sub] at hd hv hy
  have hd' := lt_min_iff.mp hd
  have hn : ‖j d‖ = 1 := by
    rw [sub_eq_add_neg] at hd
    have H := norm_eq_of_add_norm_lt_max
      (hd.trans_le ((min_le_left _ _).trans (hu.ge.trans (le_max_left _ _))))
    rwa [norm_neg, hu, eq_comm] at H
  refine ⟨d, v, (hφ _).trans hn, ?_⟩
  have H : φ d * x - φ v = g (u * b) * (x - (y : F)) +
      (g (u * a - j v) - g (u * b - j d) * x) := by
    rw [mul_sub, he', g.map_sub (u * a) (j v), g.map_sub (u * b) (j d)]
    change g (j d) * x - g (j v) = _
    ring
  rw [H, sub_eq_add_neg (g (u * a - j v))]
  refine (norm_add_le_max _ _).trans (max_le ?_ ((norm_add_le_max _ _).trans (max_le ?_ ?_)))
  · rw [norm_mul, hg, hu, one_mul]
    exact hy.le
  · rw [hg]
    exact hv.le
  · rw [norm_neg, norm_mul, hg]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      (norm_nonneg _)).trans ((lt_div_iff₀ (by positivity : 0 < ‖x‖ + 1)).mp hd'.2).le

end ScottishTwentyFive.Eventual.Stable
end
