module
public import LocalPerfectoid.Questions.Q25.KummerApprox

/-! # Detection after projection to the p-divisible part -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Stable.Kummer

open Finset MvPolynomial IsUltrametricDist

variable {σ C F : Type} [NontriviallyNormedField C] [NontriviallyNormedField F]
    {φ : MvPolynomial σ C →+* F}

local notation "T" => MvPolynomial σ C
local notation "N" => σ →₀ ℕ

variable [IsUltrametricDist F] (p : ℕ) [hp : Fact p.Prime]

local notation "P" => ‖(p : F)‖

theorem sub_estimate {a b c d : F} {r : ℝ} (h : ‖a - b‖ ≤ r) (k : ‖c - d‖ ≤ r) :
    ‖(a - c) - (b - d)‖ ≤ r := by
  rw [sub_sub_sub_comm]
  exact (norm_sub _ _).trans (max_le h k)

theorem Gauss.detect (G : Gauss φ) (hp0 : 0 < P) (hp1 : P < 1)
    {α δ : ℝ} (hδ : P * α ^ p ≤ δ) {a b u v z : F} (ha : ‖a‖ ≤ α)
    (hb : ‖b‖ ≤ α) (x : pureField p φ) (hx : Near P (a ^ p) (x : F))
    (hv : v - (x : F) ∈ mixed p φ) (hz : z ∈ mixed p φ)
    (hu : ‖u - b ^ p - z‖ ≤ δ) (huv : ‖u - v‖ ≤ δ) : ‖a - b‖ ^ p ≤ δ := by
  obtain ⟨y, hy⟩ := G.purePow p hp0 hp1 b
  have hax : ‖a ^ p - (x : F)‖ ≤ δ :=
    le_trans hx ((mul_le_mul_of_nonneg_left
      (by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) ha _) hp0.le).trans hδ)
  have hby : ‖b ^ p - (y : F)‖ ≤ δ :=
    le_trans hy ((mul_le_mul_of_nonneg_left
      (by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hb _) hp0.le).trans hδ)
  have hxy : ‖(x : F) - (y : F)‖ ≤ δ := by
    apply (G.sep ((pureField p φ).sub_mem x.property y.property)
      ((mixed p φ).sub_mem hv hz)).trans
    rw [show (x : F) - (y : F) + (v - (x : F) - z) = (v - u) +
      ((u - b ^ p - z) + (b ^ p - (y : F))) by ring]
    apply (norm_add_le_max _ _).trans
    rw [norm_sub_rev v]
    exact max_le huv ((norm_add_le_max _ _).trans (max_le hu hby))
  rw [← norm_pow]
  have hdiff := sub_estimate hax hby
  rw [← sub_add_cancel ((a - b) ^ p) (a ^ p - b ^ p)]
  apply (norm_add_le_max _ _).trans (max_le ((frob_sub p ha hb).trans hδ) ?_)
  rw [← sub_add_cancel (a ^ p - b ^ p) ((x : F) - (y : F))]
  exact (norm_add_le_max _ _).trans (max_le hdiff hxy)

end ScottishTwentyFive.Eventual.Stable.Kummer
end
