module

public import LocalPerfectoid.Questions.Q30.ZeroKernel

/-!
# The uniform chart inside the ordinary ring with extra variables

Coefficients satisfying the chart conditions lift without changing
the Gauss norm. Taking the disc coefficients at a given radius first
produces a formal series in the extra variables.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty.Deformation.Range
open Annulus Disc Filter Topology Patching.Restricted
variable {F : Type} [Field F] {l r t : ℝ} {n : ℕ}

abbrev Outer (F : Type) [Field F] (l r : ℝ) (n : ℕ) := Gauss n (Raw F l r)

def embedVars (F : Type) [Field F] (l r : ℝ) (n : ℕ) :
    WithVars F l r n →+* Outer F l r n :=
  gaussMap n (chart F l r).subtype continuous_subtypeVal

theorem coeff_embed (x : WithVars F l r n) (j : Fin n →₀ ℕ) :
    MvPowerSeries.coeff j (embedVars F l r n x).val =
      (MvPowerSeries.coeff j x.val).val := rfl

theorem embed_injective : Function.Injective (embedVars F l r n) := by
  intro x y he
  apply Subtype.ext
  apply MvPowerSeries.ext
  intro j
  have h := congrArg (fun z : Outer F l r n ↦ MvPowerSeries.coeff j z.val) he
  rw [coeff_embed,coeff_embed] at h
  exact Subtype.ext h

theorem range_iff (x : Outer F l r n) :
    x ∈ (embedVars F l r n).range ↔ ∀ j, MvPowerSeries.coeff j x.val ∈ chart F l r := by
  constructor
  · rintro ⟨y,rfl⟩ j
    rw [coeff_embed]
    exact (MvPowerSeries.coeff j y.val).property
  intro hx
  obtain ⟨x,rfl⟩ := gaussEquiv.surjective x
  let v (j : Fin n →₀ ℕ) : Piece F l r := ⟨Patching.Restricted.entry x j,hx j⟩
  have hv : Tendsto v cofinite (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have h := tendsto_zero_iff_norm_tendsto_zero.mp (Patching.Restricted.null x)
    exact h
  refine ⟨gaussEquiv (ofCoeff v hv),?_⟩
  exact Subtype.ext (MvPowerSeries.ext (fun _ ↦ rfl))

def atDisc (hl : l ≤ t) (hr : t ≤ r) (x : Outer F l r n) (k : ℕ) :
    MvPowerSeries (Fin n) (Fibre F t) :=
  fun j ↦ atRadius hl hr (MvPowerSeries.coeff j x.val) k

theorem coeff_atDisc (hl : l ≤ t) (hr : t ≤ r) (x : Outer F l r n) (k : ℕ)
    (j : Fin n →₀ ℕ) :
    MvPowerSeries.coeff j (atDisc hl hr x k) =
      atRadius hl hr (MvPowerSeries.coeff j x.val) k := rfl

theorem atDisc_mul (hl : l ≤ t) (hr : t ≤ r) (x y : Outer F l r n) (k : ℕ) :
    atDisc hl hr (x*y) k =
      ∑ ij ∈ Finset.antidiagonal k, atDisc hl hr x ij.1 * atDisc hl hr y ij.2 := by
  apply MvPowerSeries.ext
  intro j
  rw [coeff_atDisc, Subring.coe_mul, MvPowerSeries.coeff_mul, map_sum]
  have h (s : Finset ((Fin n →₀ ℕ) × (Fin n →₀ ℕ))) (g : ((Fin n →₀ ℕ) × (Fin n →₀ ℕ)) → Raw F l r) :
      atRadius hl hr (∑ i ∈ s, g i) k = ∑ i ∈ s, atRadius hl hr (g i) k := by
    simp only [atRadius,map_sum]
  rw [h]
  simp only [atRadius_mul,MvPowerSeries.coeff_mul,coeff_atDisc]
  rw [Finset.sum_comm]

theorem atDisc_ne_zero (hl : l ≤ t) (hr : t ≤ r) (x : WithVars F l r n)
    (hx : zeroVars F l r n x ≠ 0) : atDisc hl hr (embedVars F l r n x) 0 ≠ 0 := by
  intro h
  apply hx
  apply Subtype.ext
  apply MvPowerSeries.ext
  intro j
  have e := congrArg (MvPowerSeries.coeff j) h
  rw [coeff_atDisc,coeff_embed,atRadius,map_zero] at e
  rw [Subring.coe_zero,map_zero]
  exact (map_eq_zero_iff _ (ev_inj hl hr)).mp e

end ScottishThirty.Deformation.Range
end
