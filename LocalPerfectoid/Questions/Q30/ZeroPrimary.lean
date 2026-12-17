module

public import LocalPerfectoid.Questions.Q30.ZeroPowers
public import Mathlib.RingTheory.Ideal.IsPrimary

/-!
# Primary powers of the zero-section ideal

Read the first surviving coefficient of X as one series in the remaining
variables. Its product with the constant coefficient detects cancellation
by every section off the zero-section prime.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty.Deformation.Range
open Annulus Radii Disc
variable {F : Type} [Field F] {l r : ℝ} {n : ℕ}

def slice (k : ℕ) (x : WithVars F l r n) : MvPowerSeries (Fin n) (SectionRing F l r) :=
  fun j ↦ entry k (MvPowerSeries.coeff j x.val).val

theorem coeff_slice (k : ℕ) (x : WithVars F l r n) (j : Fin n →₀ ℕ) :
    MvPowerSeries.coeff j (slice k x) = entry k (MvPowerSeries.coeff j x.val).val := rfl

theorem slice_mul (k : ℕ) (x y : WithVars F l r n) :
    slice k (x*y) = ∑ ij ∈ Finset.antidiagonal k, slice ij.1 x * slice ij.2 y := by
  apply MvPowerSeries.ext
  intro j
  rw [coeff_slice,Subring.coe_mul,MvPowerSeries.coeff_mul,
    AddSubmonoidClass.coe_finsetSum,map_sum,map_sum]
  simp only [Subring.coe_mul,entry_mul,MvPowerSeries.coeff_mul,coeff_slice]
  rw [Finset.sum_comm]

variable [CharP F 2]

theorem power_iff_slice (hl : l < b) (h : l ≤ r) (m : ℕ) (x : WithVars F l r n) :
    x ∈ RingHom.ker (zeroVars F l r n) ^ m ↔ ∀ k < m, slice k x = 0 := by
  rw [mem_power_vars hl h]
  constructor
  · intro hx k hk
    exact MvPowerSeries.ext fun j ↦ by rw [coeff_slice,hx j k hk,map_zero]
  intro hx j k hk
  rw [← coeff_slice,hx k hk,map_zero]

theorem power_cancel (hl : l < b) (h : l ≤ r) {m : ℕ} (x y : WithVars F l r n)
    (he : x*y ∈ RingHom.ker (zeroVars F l r n) ^ m)
    (hy : y ∉ RingHom.ker (zeroVars F l r n)) :
    x ∈ RingHom.ker (zeroVars F l r n) ^ m := by
  let := ordinary_domain (Residue F) h
  have hy' : slice 0 y ≠ 0 := by
    intro hz
    apply hy
    rw [← pow_one (RingHom.ker _),power_iff_slice hl h]
    exact fun k hk ↦ (show k = 0 by omega).symm ▸ hz
  rw [power_iff_slice hl h] at he ⊢
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    have e := he k hk
    rw [slice_mul,Finset.sum_eq_single (k,0)] at e
    · exact (mul_eq_zero.mp e).resolve_right hy'
    · rintro ⟨i,j⟩ hij hne
      have ht : i+j = k := Finset.mem_antidiagonal.mp hij
      have hi : i < k := by
        by_contra! hh
        exact hne (Prod.ext (by dsimp; omega) (by dsimp; omega))
      change slice i x * slice j y = 0
      rw [ih i hi (hi.trans hk),zero_mul]
    simp

theorem power_primary (hl : l < b) (h : l ≤ r) (n m : ℕ) (hm : 0 < m) :
    (RingHom.ker (zeroVars F l r n) ^ m).IsPrimary := by
  rw [Ideal.isPrimary_iff]
  refine ⟨ne_top_of_le_ne_top (kernel_prime F h n).ne_top (Ideal.pow_le_self hm.ne'),?_⟩
  intro x y he
  by_cases hy : y ∈ RingHom.ker (zeroVars F l r n)
  · exact Or.inr ⟨m,Ideal.pow_mem_pow hy m⟩
  exact Or.inl (power_cancel hl h x y he hy)

end ScottishThirty.Deformation.Range
end
