module

public import LocalPerfectoid.Questions.Q30.Restricted
public import TauCeti.RingTheory.Huber.Restricted.OneVariable
public import TauCeti.RingTheory.MvPowerSeries.NonZeroDivisors

/-!
# One-variable restricted series with power-multiplicative coefficient norm

The smallest exponent attaining the Gauss norm of a nonzero series
controls the coefficient of twice that exponent in its square.
-/

@[expose] public section
noncomputable section

namespace ScottishThirty.Disc

open TauCeti.Huber Filter Topology IsUltrametricDist
open Patching

abbrev Series (R : Type) [NormedCommRing R] [IsUltrametricDist R] := Restricted.Series 1 R

variable {R : Type} [NormedCommRing R] [IsUltrametricDist R]

instance : NormedCommRing (Series R) :=
  NormedCommRing.induced _ (Restricted.Gauss 1 R) Restricted.gaussEquiv
    Restricted.gaussEquiv.injective

theorem norm_gauss (x : Series R) : ‖Restricted.gaussEquiv x‖ = ‖x‖ := rfl

instance : IsUltrametricDist (Series R) := by
  apply isUltrametricDist_of_forall_norm_add_le_max_norm
  intro x y
  rw [← norm_gauss, map_add, ← norm_gauss x, ← norm_gauss y]
  exact norm_add_le_max _ _

instance [CompleteSpace R] : CompleteSpace (Series R) := by
  have h : Isometry (Restricted.gaussEquiv : Series R ≃+* Restricted.Gauss 1 R) :=
    AddMonoidHomClass.isometry_of_norm _ norm_gauss
  exact (h.isUniformInducing.completeSpace_congr Restricted.gaussEquiv.surjective).mpr
    inferInstance

theorem domain [IsDomain R] : IsDomain (Series R) := inferInstance

def C : R →+* Series R := algebraMap R (Series R)

def X : Series R := restrictedX 0

def entry (n : ℕ) : Series R →+ R :=
  (MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) n)).toAddMonoidHom.comp
    (restrictedMvPowerSeriesSubring 1 R).subtype.toAddMonoidHom

theorem entry_eq (n : ℕ) (x : Series R) :
    entry n x = MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) n) x.val := rfl

theorem entry_rename (n : ℕ) (x : Series R) :
    entry n x = PowerSeries.coeff n (MvPowerSeries.rename finOneEquiv x.val) :=
  (PowerSeries.coeff_rename finOneEquiv x.val n).symm

private theorem single (μ : Fin 1 →₀ ℕ) : Finsupp.single (0 : Fin 1) (μ 0) = μ := by
  apply Finsupp.ext
  intro i
  have : i = 0 := Subsingleton.elim _ _
  simp [this]

theorem ext {x y : Series R} (h : ∀ n, entry n x = entry n y) : x = y := by
  apply Restricted.ext
  intro μ
  simpa only [entry_eq, single, Restricted.entry] using h (μ 0)

@[simp] theorem entry_C (n : ℕ) (a : R) : entry n (C a) = if n = 0 then a else 0 := by
  rw [entry_eq, C, coe_algebraMap_restrictedMvPowerSeriesSubring]
  change MvPowerSeries.coeff _ (MvPowerSeries.C a) = _
  simp [MvPowerSeries.coeff_C]

@[simp] theorem entry_X (n : ℕ) : entry n (X : Series R) = if n = 1 then 1 else 0 := by
  rw [entry_eq, X, coe_restrictedX, MvPowerSeries.coeff_X]
  simp

theorem entry_mul (n : ℕ) (x y : Series R) :
    entry n (x*y) = ∑ ij ∈ Finset.antidiagonal n, entry ij.1 x * entry ij.2 y := by
  simp only [entry_rename, Subring.coe_mul, map_mul, PowerSeries.coeff_mul]

@[simp] theorem entry_mul_X (n : ℕ) (x : Series R) : entry (n+1) (x*X) = entry n x := by
  rw [entry_eq, entry_eq, Subring.coe_mul, X, coe_restrictedX, Finsupp.single_add,
    MvPowerSeries.X, MvPowerSeries.coeff_add_mul_monomial, mul_one]

@[simp] theorem entry_zero_mul_X (x : Series R) : entry 0 (x*X) = 0 := by
  rw [entry_eq, Subring.coe_mul, X, coe_restrictedX, Finsupp.single_zero,
    MvPowerSeries.coeff_zero_mul_X]

@[simp] theorem entry_C_mul (n : ℕ) (a : R) (x : Series R) :
    entry n (C a * x) = a * entry n x := by
  rw [entry_eq, Subring.coe_mul, C, coe_algebraMap_restrictedMvPowerSeriesSubring]
  exact MvPowerSeries.coeff_C_mul _ _ _

theorem entry_bound (n : ℕ) (x : Series R) : ‖entry n x‖ ≤ ‖x‖ :=
  Restricted.entry_le x (Finsupp.single 0 n)

theorem exists_entry_norm (x : Series R) : ∃ n, ‖entry n x‖ = ‖x‖ := by
  obtain ⟨μ,hμ⟩ := MvPowerSeries.exists_norm_coeff_eq_norm (Restricted.gaussEquiv x)
  refine ⟨μ 0, ?_⟩
  rwa [Restricted.coe_gaussEquiv, norm_gauss, ← single μ] at hμ

theorem norm_le {x : Series R} {b : ℝ} (h : ∀ n, ‖entry n x‖ ≤ b) : ‖x‖ ≤ b := by
  obtain ⟨n,hn⟩ := exists_entry_norm x
  rw [← hn]
  exact h n

@[simp] theorem norm_C (a : R) : ‖C a‖ = ‖a‖ := by
  refine le_antisymm (norm_le fun n ↦ ?_) ?_
  · rw [entry_C]
    split <;> simp
  · simpa using entry_bound 0 (C a)

@[simp] theorem norm_X : ‖(X : Series R)‖ = ‖(1 : R)‖ := by
  refine le_antisymm (norm_le fun n ↦ ?_) ?_
  · rw [entry_X]
    split <;> simp
  · simpa using entry_bound 1 (X : Series R)

instance [NormOneClass R] : NormOneClass (Series R) where
  norm_one := by simpa using norm_C (1 : R)

@[simp] theorem entry_zero_mul (x y : Series R) :
    entry 0 (x*y) = entry 0 x * entry 0 y := by
  simp [entry_mul]

theorem entry_null (x : Series R) : Tendsto (fun n ↦ entry n x) atTop (𝓝 0) := by
  rw [← Nat.cofinite_eq_atTop]
  exact (Restricted.null x).comp
    (Finsupp.uniqueEquiv (0 : Fin 1)).symm.injective.tendsto_cofinite

private theorem first_max (x : Series R) :
    ∃ n, ‖entry n x‖ = ‖x‖ ∧ ∀ i < n, ‖entry i x‖ < ‖x‖ := by
  classical
  have h := exists_entry_norm x
  exact ⟨Nat.find h, Nat.find_spec h, fun i hi ↦
    lt_of_le_of_ne (entry_bound i x) (Nat.find_min h hi)⟩

private theorem sum_lt {ι : Type} (s : Finset ι) (v : ι → R)
    {b : ℝ} (hb : 0 < b) (h : ∀ i ∈ s, ‖v i‖ < b) : ‖∑ i ∈ s, v i‖ < b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hb
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (norm_add_le_max _ _).trans_lt (max_lt (h _ (Finset.mem_insert_self _ _))
      (ih fun j hj ↦ h _ (Finset.mem_insert_of_mem hj)))

private theorem norm_sq (h : IsPowMul (‖·‖ : R → ℝ)) (x : Series R) :
    ‖x^2‖ = ‖x‖^2 := by
  refine (norm_pow_le' x (by decide : 0 < 2)).antisymm ?_
  by_cases hx : x = 0
  · simp [hx]
  have hx' := norm_pos_iff.mpr hx
  obtain ⟨m,hm,hm'⟩ := first_max x
  let v (ij : ℕ × ℕ) := entry ij.1 x * entry ij.2 x
  let s := Finset.antidiagonal (m+m)
  have hm₀ : (m,m) ∈ s := Finset.mem_antidiagonal.mpr rfl
  have hd : ‖v (m,m)‖ = ‖x‖^2 := by
    change ‖entry m x * entry m x‖ = _
    rw [← sq, ← hm]
    exact h _ (show 1 ≤ 2 by decide)
  have hs : ‖∑ ij ∈ s.erase (m,m), v ij‖ < ‖x‖^2 := by
    apply sum_lt _ _ (pow_pos hx' _)
    rintro ⟨i,j⟩ hij
    obtain ⟨hne,hs⟩ := Finset.mem_erase.mp hij
    have he : i+j = m+m := Finset.mem_antidiagonal.mp hs
    simp only [ne_eq, Prod.mk.injEq] at hne
    change ‖entry i x * entry j x‖ < _
    refine (norm_mul_le _ _).trans_lt ?_
    rw [sq]
    by_cases hi : i < m
    · exact (mul_le_mul_of_nonneg_left (entry_bound _ x) (norm_nonneg _)).trans_lt
        (mul_lt_mul_of_pos_right (hm' i hi) hx')
    · have hj : j < m := by omega
      exact (mul_le_mul_of_nonneg_right (entry_bound _ x) (norm_nonneg _)).trans_lt
        (mul_lt_mul_of_pos_left (hm' j hj) hx')
  refine le_trans ?_ (entry_bound (m+m) (x^2))
  rw [sq x, entry_mul, ← Finset.add_sum_erase s v hm₀,
    norm_add_eq_max_of_norm_ne_norm (hs.trans_eq hd.symm).ne', hd]
  exact le_max_left _ _

/-- The Gauss norm is power-multiplicative whenever the coefficient norm is. -/
theorem isPowMul (h : IsPowMul (‖·‖ : R → ℝ)) : IsPowMul (‖·‖ : Series R → ℝ) := by
  intro x n hn
  by_cases hx : x = 0
  · simp [hx, zero_pow (show n ≠ 0 by omega)]
  have hp := norm_pos_iff.mpr hx
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    by_cases h1 : n = 1
    · subst n
      exact norm_sq h x
    change ‖x^n‖ = ‖x‖^n at ih
    have hn' : 0 < n-1 := by omega
    apply (norm_pow_le' x (by omega : 0 < n+1)).antisymm
    apply le_of_mul_le_mul_right _ (pow_pos hp (n-1))
    calc
      ‖x‖^(n+1) * ‖x‖^(n-1) = ‖x^n‖^2 := by
        rw [ih, ← pow_add, ← pow_mul, show n+1+(n-1) = n*2 by omega]
      _ = ‖x^(n+1) * x^(n-1)‖ := by
        rw [← norm_sq h, ← pow_add, ← pow_mul, show n+1+(n-1) = n*2 by omega]
      _ ≤ _ := (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_left (norm_pow_le' _ hn') (norm_nonneg _))

end ScottishThirty.Disc
end
