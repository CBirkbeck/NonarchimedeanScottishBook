module
public import LocalPerfectoid.Questions.Q32.ScalarExtension
public import LocalPerfectoid.Questions.Q02.SpectralModel
import Mathlib.Analysis.Normed.Module.Seminorm.Norm

/-! # Gauges normalized relative to the base field -/

@[expose] public section
noncomputable section
namespace ScottishThirtyTwo.Laurent
open TauCeti TauCeti.Huber Filter Topology ScottishBook.Question02.Graph
variable {K R : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CommRing R] [UniformSpace R] [IsTopologicalRing R] [IsTateRing R]
    [IsUniformAddGroup R] [T2Space R]

omit [IsUniformAddGroup R] [T2Space R] in
theorem chooseGauge (g : K →+* R) (hg : Continuous g) :
    ∃ (d : TateNormDatum R) (u : Kˣ), d.pseudoUniformizer = Units.map g u ∧
      d.radius = ‖(u : K)‖ := by
  obtain ⟨d⟩ := (inferInstance : Nonempty (TateNormDatum R))
  obtain ⟨a, ha⟩ := IsTateRing.exists_isPseudoUniformizer (A := K)
  obtain ⟨ha₀, ha₁⟩ := isPseudoUniformizer_iff_norm_lt_one.mp ha
  have ht := (ha.map hg).isTopologicallyNilpotent
  obtain ⟨n, hn, hm⟩ := ((eventually_gt_atTop 0).and (ht.eventually_mem
    (d.isOpen_ringOfDefinition.mem_nhds d.ringOfDefinition.zero_mem))).exists
  have he : IsPseudoUniformizer (a ^ n) :=
    isPseudoUniformizer_iff_norm_lt_one.mpr ⟨pow_ne_zero _ ha₀, by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) ha₁ hn.ne'⟩
  let u := Units.mk0 (a ^ n) (pow_ne_zero _ ha₀)
  exact ⟨⟨d.ringOfDefinition, d.isOpen_ringOfDefinition, d.isBounded_ringOfDefinition,
    Units.map g.toMonoidHom u, (he.map hg).isTopologicallyNilpotent, by
      change g (a ^ n) ∈ _
      rwa [map_pow], ‖(u : K)‖, norm_pos_iff.mpr u.ne_zero,
    (isPseudoUniformizer_iff_norm_lt_one.mp he).2⟩, u, rfl, rfl⟩

omit [IsUltrametricDist K] [IsTateRing R] in
theorem gauge_bound {A : Type} [NormedCommRing A] [NormedAlgebra K A]
    (d : TateNormDatum R) (u : Kˣ) (f : A →+* R) (hf : Continuous f)
    (he : d.pseudoUniformizer = Units.map (f.comp (algebraMap K A)) u)
    (hr : d.radius = ‖(u : K)‖) :
    letI := tateNormedCommRing d
    Bdd f := by
  let := tateNormedCommRing d
  have hu : 1 < ‖(u : K)⁻¹‖ := by
    rw [norm_inv, ← hr]; exact d.one_lt_radius_inv
  obtain ⟨ε, hε, hs⟩ := Metric.continuous_iff.mp hf 0 1 one_pos
  refine ⟨ε⁻¹ * ‖(u : K)⁻¹‖, by positivity, ?_⟩
  intro x
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨n, hn, hn', _, hl⟩ := rescale_to_shell_zpow hu hε hx
  have h := hs ((u : K)⁻¹ ^ n • x) (by rwa [dist_zero_right])
  rw [map_zero, dist_zero_right, Algebra.smul_def, map_mul] at h
  have heq : (↑(d.pseudoUniformizer ^ (-n)) : R) =
      f (algebraMap K A ((u : K)⁻¹ ^ n)) := by
    rw [he, ← map_zpow, Units.coe_map, Units.val_zpow_eq_zpow_val, zpow_neg, inv_zpow]
    rfl
  rw [← heq, norm_tateNormedCommRing, tateNorm_zpow_mul, hr] at h
  rw [norm_zpow, norm_inv, inv_zpow, inv_inv] at hl
  rw [zpow_neg, inv_mul_lt_iff₀ (zpow_pos (norm_pos_iff.mpr u.ne_zero) _), mul_one] at h
  rw [norm_tateNormedCommRing, norm_inv]
  exact h.le.trans hl

omit [IsUltrametricDist K] [IsTateRing R] in
theorem spectral_bound (g : K →+* R) (hg : Continuous g)
    (d : TateNormDatum R) (u : Kˣ) (he : d.pseudoUniformizer = Units.map g u)
    (hr : d.radius = ‖(u : K)‖) (x : K) : spectralSeminorm d (g x) ≤ ‖x‖ := by
  obtain ⟨C, _, h⟩ := gauge_bound d u g hg he hr
  by_cases hx : x = 0
  · simp [hx]
  by_contra! hlt
  have hp := norm_pos_iff.mpr hx
  have ht := tendsto_pow_atTop_atTop_of_one_lt (one_lt_div hp |>.mpr hlt)
  obtain ⟨n, hn, hl⟩ := ((eventually_gt_atTop 0).and (ht.eventually (eventually_gt_atTop C))).exists
  rw [div_pow, lt_div_iff₀ (pow_pos hp n), ← isPowMul_spectralSeminorm d _ hn,
    ← map_pow, ← norm_pow] at hl
  have h' := h (x ^ n)
  rw [norm_tateNormedCommRing] at h'
  exact hl.not_ge ((spectralSeminorm_le_tateNorm d _).trans h')

end ScottishThirtyTwo.Laurent
end
