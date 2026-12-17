module

public import LocalPerfectoid.Questions.Q30.RangeTate
public import LocalPerfectoid.Questions.Q30.Endpoints
import Mathlib.Topology.MetricSpace.Antilipschitz

/-!
# Strict principal multiplication with extra Tate variables

Injectivity at each endpoint survives adjoining restricted variables.
The smaller endpoint norm of the multiplier gives a positive lower
bound on the entire interval, including when the endpoints coincide.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty.Deformation.Range
open Patching Patching.Restricted Topology Filter
open scoped NNReal
variable {F : Type} [Field F] {l r u v t : ℝ} {n : ℕ}

abbrev WithVars (F : Type) [Field F] (l r : ℝ) (n : ℕ) := Gauss n (Piece F l r)

abbrev shrink (n : ℕ) (hu : l ≤ u) (h : u ≤ v) (hv : v ≤ r) :
    WithVars F l r n →+* WithVars F u v n :=
  gaussMap n (restrict hu h hv) (restrict_cont hu h hv)

theorem shrink_inj (n : ℕ) (hu : l ≤ u) (h : u ≤ v) (hv : v ≤ r) :
    Function.Injective (shrink (F := F) n hu h hv) := by
  intro x y he
  apply Subtype.ext
  apply MvPowerSeries.ext
  intro i
  apply restrict_inj hu h hv
  exact congrArg (fun z ↦ MvPowerSeries.coeff i z.val) he

theorem vars_endpoints (h : l ≤ r) (x : WithVars F l r n) :
    ‖x‖ = max ‖shrink n le_rfl le_rfl h x‖ ‖shrink n h le_rfl le_rfl x‖ := by
  have hi : Isometry (fun x : Piece F l r ↦
      (restrict le_rfl le_rfl h x, restrict h le_rfl le_rfl x)) := by
    apply (AddMonoidHomClass.isometry_iff_norm
      ((restrict (F := F) le_rfl le_rfl h).prod (restrict h le_rfl le_rfl))).mpr
    exact fun y ↦ (endpoints h y).symm
  exact diag_norm (gauss_isometry n (restrict_cont ..) (restrict_cont ..) hi) x

theorem vars_fibre_mul (x y : WithVars F t t n) : ‖x * y‖ = ‖x‖ * ‖y‖ := by
  let _ : NormMulClass (Piece F t t) := ⟨fibre_mul⟩
  exact norm_mul x y

theorem lower (h : l ≤ r) (g x : WithVars F l r n) :
    min ‖shrink n le_rfl le_rfl h g‖ ‖shrink n h le_rfl le_rfl g‖ * ‖x‖ ≤ ‖g * x‖ := by
  rw [vars_endpoints h x, vars_endpoints h (g * x), map_mul, map_mul, vars_fibre_mul,
    vars_fibre_mul, mul_max_of_nonneg _ _ (le_min (norm_nonneg _) (norm_nonneg _))]
  exact max_le_max (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _))

theorem closed_mul (h : l ≤ r) {g : WithVars F l r n} (hg : g ≠ 0) :
    IsClosedEmbedding (fun x ↦ g * x) := by
  let c := min ‖shrink n le_rfl le_rfl h g‖ ‖shrink n h le_rfl le_rfl g‖
  have hc : 0 < c := lt_min
    (norm_pos_iff.mpr ((map_ne_zero_iff _ (shrink_inj ..)).mpr hg))
    (norm_pos_iff.mpr ((map_ne_zero_iff _ (shrink_inj ..)).mpr hg))
  let K : ℝ≥0 := ⟨c⁻¹, inv_nonneg.mpr hc.le⟩
  have hK : AntilipschitzWith K (fun x ↦ g * x) := by
    apply AntilipschitzWith.of_le_mul_dist
    intro x y
    rw [dist_eq_norm, dist_eq_norm, ← mul_sub]
    change ‖x - y‖ ≤ c⁻¹ * ‖g * (x - y)‖
    rw [le_inv_mul_iff₀ hc]
    exact lower h g _
  exact hK.isClosedEmbedding (uniformContinuous_addMonoidHom_of_continuous
    (f := AddMonoidHom.mulLeft g) (continuous_const.mul continuous_id))

theorem vars_isometry (n : ℕ) (hl : l ≤ t) (hr : t ≤ r) :
    Isometry (fun x : WithVars F l r n ↦
      (shrink n le_rfl hl hr x, shrink n hl hr le_rfl x)) :=
  gauss_isometry n (restrict_cont ..) (restrict_cont ..) (isometry hl hr)

theorem vars_glue (hl : l ≤ t) (hr : t ≤ r) (x : WithVars F l t n) (y : WithVars F t r n)
    (hxy : shrink n hl le_rfl le_rfl x = shrink n le_rfl le_rfl hr y) :
    ∃ z : WithVars F l r n, shrink n le_rfl hl hr z = x ∧ shrink n hl hr le_rfl z = y := by
  obtain ⟨x, rfl⟩ := gaussEquiv.surjective x
  obtain ⟨y, rfl⟩ := gaussEquiv.surjective y
  have he (i) : restrict hl le_rfl le_rfl (entry x i) =
      restrict le_rfl le_rfl hr (entry y i) :=
    congrArg (fun z ↦ MvPowerSeries.coeff i z.val) hxy
  choose z hx hy using fun i ↦ glue hl hr _ _ (he i)
  have hz : Tendsto z Filter.cofinite (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp_rw [piece_norm hl hr, hx, hy]
    simpa using ((Restricted.null x).norm.max (Restricted.null y).norm)
  refine ⟨gaussEquiv (ofCoeff z hz), ?_, ?_⟩
  · rw [shrink, gaussMap_apply]
    exact congrArg gaussEquiv (Restricted.ext hx)
  · rw [shrink, gaussMap_apply]
    exact congrArg gaussEquiv (Restricted.ext hy)

end ScottishThirty.Deformation.Range
end
