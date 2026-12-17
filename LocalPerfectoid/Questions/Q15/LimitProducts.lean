module
public import LocalPerfectoid.Questions.Q15.Obstruction
public import LocalPerfectoid.Questions.Q15.EmptyBalls
public import TauCeti.Topology.Algebra.Valued.Integer
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Products of elements with summable valuations -/

@[expose] public section
noncomputable section
namespace ScottishFifteen
open TauCeti Metric UniformSpace IsUltrametricDist Filter Topology
open scoped NormedField Valued

variable {K V : Type} [NontriviallyNormedField K]
    [CommRing V] (ι : V →+* K) (a : ℕ → V)

theorem norm_product_limit {w : ℕ → ℝ} {D : ℝ} (ha : ∀ i, ‖ι (a i)‖ = Real.exp (-w i))
    (hw : HasSum w D) :
    Tendsto (fun n ↦ ‖ι (∏ i ∈ Finset.range n, a i)‖) atTop (𝓝 (Real.exp (-D))) := by
  have ht := (Real.continuous_exp.tendsto _).comp hw.neg.tendsto_sum_nat
  convert ht using 1
  ext n
  simp only [map_prod, norm_prod, ha, Function.comp_apply, Real.exp_sum]

theorem lcm_of_weights (hd : ∀ x y, x ∣ y ↔ ‖ι y‖ ≤ ‖ι x‖)
    {w : ℕ → ℝ} {D : ℝ} (ha : ∀ i, ‖ι (a i)‖ = Real.exp (-w i))
    (hw : HasSum w D) {c : V} (hc : ‖ι c‖ = Real.exp (-D)) (x : V) :
    (∀ n : ℕ, (∏ i ∈ Finset.range n, a i) ∣ x) ↔ c ∣ x := by
  have ht := norm_product_limit ι a ha hw
  simp only [hd, hc]
  refine ⟨fun h ↦ ge_of_tendsto ht (Eventually.of_forall h), fun h n ↦ h.trans ?_⟩
  refine Antitone.le_of_tendsto ?_ ht n
  apply antitone_nat_of_succ_le
  intro m
  exact (hd _ _).mp (by rw [Finset.prod_range_succ]; exact dvd_mul_right _ _)

theorem sum_weights {p : ℕ} {q : ℝ} (hq : 0 ≤ q) (hp : (p : ℝ) * q < 1) :
    HasSum (fun i : ℕ ↦ ((p ^ (i + 1) : ℕ) : ℝ) * q ^ i) (p * (1 - (p : ℝ) * q)⁻¹) := by
  apply ((hasSum_geometric_of_lt_one (by positivity) hp).mul_left (p : ℝ)).congr_fun
  intro i
  push_cast
  rw [pow_succ', mul_pow, mul_assoc]

theorem weighted_lcm (hd : ∀ x y, x ∣ y ↔ ‖ι y‖ ≤ ‖ι x‖)
    {p : ℕ} {q : ℝ} (hq : 0 ≤ q) (hp : (p : ℝ) * q < 1)
    (ha : ∀ i, ‖ι (a i)‖ = Real.exp (-(q ^ i))) {b : V}
    (hb : ‖ι b‖ = Real.exp (-(p * (1 - (p : ℝ) * q)⁻¹))) (x : V) :
    (∀ n : ℕ, (∏ i ∈ Finset.range n, a i ^ (p ^ (i + 1))) ∣ x) ↔ b ∣ x := by
  apply lcm_of_weights ι _ hd _ (sum_weights hq hp) hb x
  intro i
  rw [map_pow, norm_pow, ha, ← Real.exp_natCast_mul, mul_neg]

end ScottishFifteen
end
