module

public import LocalPerfectoid.Questions.Q30.ZeroKernel

/-!
# Powers of the zero-section prime with additional Tate variables

The filtration on an interval is detected on each Tate coefficient.
For the reverse inclusion we lift bounded representations of those
coefficients, keeping one lower order of vanishing on every quotient.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty.Deformation.Range
open Annulus Radii Disc Patching.Restricted Filter Topology
variable {F : Type} [Field F] {l r : ℝ} {n : ℕ}

def coeffIdeal (n : ℕ) (I : Ideal (Piece F l r)) : Ideal (WithVars F l r n) where
  carrier := {x | ∀ j, MvPowerSeries.coeff j x.val ∈ I}
  zero_mem' := by intro j; simp
  add_mem' := by
    intro x y hx hy j
    rw [Subring.coe_add,map_add]
    exact I.add_mem (hx j) (hy j)
  smul_mem' := by
    intro x y hy j
    rw [smul_eq_mul,Subring.coe_mul,MvPowerSeries.coeff_mul]
    exact Ideal.sum_mem _ fun k _ ↦ Ideal.mul_mem_left _ _ (hy k.2)

theorem le_coeffIdeal (n : ℕ) (I : Ideal (Piece F l r)) :
    I.map (algebraMap (Piece F l r) (WithVars F l r n)) ≤ coeffIdeal n I := by
  rw [Ideal.map_le_iff_le_comap]
  intro a ha j
  rw [MvPowerSeries.coe_algebraMap_isRestrictedSubring,MvPowerSeries.coeff_C]
  split
  · exact ha
  exact I.zero_mem

variable [CharP F 2]

theorem coeff_power (hl : l < b) (h : l ≤ r) (n m : ℕ) :
    RingHom.ker (zeroVars F l r n) ^ m = coeffIdeal n (vanish F l r m) := by
  let := finiteRoots hl
  apply le_antisymm
  · have he : RingHom.ker (zeroVars F l r n) =
        Ideal.map (algebraMap (Piece F l r) (WithVars F l r n))
          (RingHom.ker (zeroSection F l r)) :=
      gauss_kernel_map n _ _ (generator F l r) (kernel_span hl h) (bounded_kernel hl h)
    rw [he,← Ideal.map_pow,power_eq_vanish hl h]
    exact le_coeffIdeal n _
  induction m with
  | zero => rw [pow_zero,Ideal.one_eq_top]; exact le_top
  | succ m ih =>
    intro y hy
    obtain ⟨x,rfl⟩ := gaussEquiv.surjective y
    have hx (j : Fin n →₀ ℕ) : Patching.Restricted.entry x j ∈ vanish F l r (m+1) :=
      hy j
    choose c he hc using fun j ↦ bounded_expansion hl h _ (hx j)
    have hd (i : Option (Free l)) : Tendsto (fun j ↦ c j i) cofinite (𝓝 0) :=
      squeeze_zero_norm (fun j ↦ (hc j i).2) (by simpa using (Patching.Restricted.null x).norm)
    let w i := gaussEquiv (ofCoeff (fun j ↦ c j i) (hd i))
    let f := algebraMap (Piece F l r) (WithVars F l r n)
    have hw : gaussEquiv x = ∑ i, f (generator F l r i) * w i := by
      apply Subtype.ext
      apply MvPowerSeries.ext
      intro j
      rw [coe_gaussEquiv,AddSubmonoidClass.coe_finsetSum,map_sum]
      simp only [f,w,Subring.coe_mul,MvPowerSeries.coe_algebraMap_isRestrictedSubring,
        MvPowerSeries.coeff_C_mul,coe_gaussEquiv]
      exact he j
    rw [hw,pow_succ']
    apply Ideal.sum_mem
    intro i _
    apply Ideal.mul_mem_mul
    · rw [kernel_span_vars hl h]
      exact Ideal.subset_span (Set.mem_range_self i)
    exact ih (show w i ∈ coeffIdeal n (vanish F l r m) from fun j ↦ (hc j i).1)

theorem mem_power_vars (hl : l < b) (h : l ≤ r) (m : ℕ) (x : WithVars F l r n) :
    x ∈ RingHom.ker (zeroVars F l r n) ^ m ↔
      ∀ j, ∀ k < m, Disc.entry k (MvPowerSeries.coeff j x.val).val = 0 := by
  rw [coeff_power hl h]
  rfl

end ScottishThirty.Deformation.Range
end
