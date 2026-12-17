module
public import LocalPerfectoid.Questions.Q25.KummerColumns
public import LocalPerfectoid.Questions.Q25.KummerTest
public import LocalPerfectoid.Questions.Q25.KummerPoly
public import LocalPerfectoid.Questions.Q25.Dual
public import LocalPerfectoid.Questions.Q25.Coordinates

/-! # Projected Kummer solvability over orthonormal extensions of Gauss fields -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Stable.Kummer

open Finset MvPolynomial IsUltrametricDist

variable {σ C F : Type} [NontriviallyNormedField C] [NontriviallyNormedField F]
    {φ : MvPolynomial σ C →+* F}

local notation "T" => MvPolynomial σ C
local notation "N" => σ →₀ ℕ
variable [Fintype σ] [DecidableEq σ] [IsUltrametricDist F]
    {I : Type} [Fintype I]
    {E : Type} [NontriviallyNormedField E] [IsUltrametricDist E] [NormedAlgebra F E]
    (p : ℕ) [hp : Fact p.Prime]

local notation "P" => ‖(p : F)‖
local notation "H" => pureField p φ
local notation "J" => σ → Fin p

/-- The projected Kummer equation over a finite orthonormal extension.
Both the approximation and the norm bounds are simultaneous in all coordinates. -/
theorem Gauss.solve_coords [IsAlgClosed C] (G : Gauss φ) (hp0 : 0 < P) (hp1 : P < 1)
    (e : I → E) (he : ∀ i, ‖e i‖ = 1)
    (c : I → E →ₗ[F] F) (hc : ∀ i x, ‖c i x‖ ≤ ‖x‖)
    (hc₁ : ∀ a : I → F, ∀ i, c i (∑ j, a j • e j) = a i)
    (hc₂ : ∀ x : E, ∑ i, c i x • e i = x) :
    Solver E p := by
  classical
  have hs (k j : I) := G.split p hp0 hp1 (c j ((e k) ^ p))
    ((hc j _).trans_eq (by rw [norm_pow, he, one_pow]))
  choose a ha ha' using hs
  let A : I → I × J → H := fun k j ↦ a k j.1 j.2
  have hA' : ∀ k j, ‖A k j‖ ≤ 1 := fun k j ↦ ha k j.1 j.2
  have hA : ∀ k j, ‖c j ((e k) ^ p) - ∑ l, ((A k (j, l)) : F) * mon p φ l‖ ≤ P := ha'
  obtain ⟨B, hB, hBA⟩ := matrix_left A hA' (orthogonal p G hp1 e he c hc hc₁ hc₂ A hA)
  obtain ⟨M, hM, hMA⟩ := dual p G A B hB hBA
  intro α hα hα' hαp r hr
  rw [map_prime F E p] at hαp
  obtain ⟨b, hb, hb'⟩ := G.system p hp0 hp1 hα hα' hαp
    (fun i ↦ c i r) M (fun i ↦ (hc i r).trans hr) hM
  let z := ∑ i, b i • e i
  have hz (i : I) : c i z = b i := hc₁ b i
  refine ⟨z, coords_bound e he c hc₂ z hα.le (fun i ↦ by rw [hz]; exact hb i), ?_⟩
  intro t ht
  rw [map_prime F E p]
  let δ := max (P * α ^ p) ‖r - (p : E) * z - t ^ p‖
  have hδ : P * α ^ p ≤ δ := le_max_left _ _
  let f : I → F := fun i ↦ c i t
  have hf (i : I) : ‖f i‖ ≤ α := (hc i _).trans ht
  choose x hx using fun i ↦ G.purePow p hp0 hp1 (f i)
  let v (j : I) := ∑ l, (↑(∑ k, x k * A k (j, l)) : F) * mon p φ l
  have hv (j : I) : ‖c j (t ^ p) - v j‖ ≤ δ := by
    have h := sum_coords p e he c hc A hA f x hx hp1 hα.le hf j
    rw [show ∑ i, f i • e i = t from hc₂ t] at h
    exact h.trans hδ
  let u (j : I) := c j r - (p : F) * b j
  have hu (j : I) : ‖u j - v j‖ ≤ δ := by
    apply (sub_trans (y := c j (t ^ p))).trans
    refine max_le ?_ (hv j)
    have h := hc j (r - (p : E) * z - t ^ p)
    rw [map_sub, map_sub, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul, hz, nsmul_eq_mul] at h
    exact h.trans (le_max_right _ _)
  have hδ' : 0 ≤ δ := le_trans (by positivity) hδ
  have hm (i : I) : ‖(∑ j, M i j * u j) - ∑ j, M i j * v j‖ ≤ δ := by
    rw [← sum_sub_distrib]
    apply sum_bounds _ _ hδ'
    intro j _
    rw [← mul_sub, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hM i j)).trans (hu j)
  have ht' (i : I) : ‖c i (t - z)‖ ^ p ≤ δ := by
    obtain ⟨d, hd, hd'⟩ := hb' i
    rw [map_sub, hz]
    exact G.detect p hp0 hp1 hδ (hf i) (hb i) (x i) (hx i)
      (hMA i x) hd (hd'.trans hδ) (hm i)
  obtain ⟨β, hβ, hβp⟩ : ∃ β : ℝ, 0 ≤ β ∧ β ^ p = δ :=
    ⟨δ ^ (p : ℝ)⁻¹, Real.rpow_nonneg hδ' _, Real.rpow_inv_natCast_pow hδ' hp.out.ne_zero⟩
  have hβ' (i : I) : ‖c i (t - z)‖ ≤ β := by
    by_contra! h
    exact (ht' i).not_gt (hβp.symm.trans_lt (pow_lt_pow_left₀ h hβ hp.out.ne_zero))
  exact (pow_le_pow_left₀ (norm_nonneg _) (coords_bound e he c hc₂ _ hβ hβ') p).trans_eq hβp

theorem Gauss.solver [IsAlgClosed C] (G : Gauss φ) (hp0 : 0 < P) (hp1 : P < 1)
    [Module.Finite F E] (h : UnitBasis F E) : Solver E p := by
  obtain ⟨e, c, he, hc, hc₁, hc₂⟩ := unit_coordinates h
  exact G.solve_coords p hp0 hp1 e he c hc hc₁ hc₂

end ScottishTwentyFive.Eventual.Stable.Kummer
end
