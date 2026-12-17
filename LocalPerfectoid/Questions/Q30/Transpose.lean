module

public import LocalPerfectoid.Questions.Q30.Disc

/-!
# Interchanging a disc with a restricted family

For each positive tolerance only finitely many rows can contain a
coefficient of that size. Each of those rows in turn has only finitely
many such coefficients. Thus transposition preserves restrictedness in
both directions and exchanges the two Gauss norms isometrically.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty.Disc

open Patching Filter Topology
open MvPowerSeries (coeff norm_coeff_le_norm exists_norm_coeff_eq_norm)

variable {R : Type} [NormedCommRing R] [IsUltrametricDist R] {n : ℕ}

namespace Transpose

theorem swap_null {ι κ A B D : Type} [NormedAddCommGroup A]
    [NormedAddCommGroup B] [NormedAddCommGroup D]
    (a : ι → κ → D) (r : ι → A) (c : κ → B)
    (hr : Tendsto r cofinite (𝓝 0)) (ha : ∀ i, Tendsto (a i) cofinite (𝓝 0))
    (hb : ∀ i j, ‖a i j‖ ≤ ‖r i‖) (hc : ∀ j, ∃ i, ‖a i j‖ = ‖c j‖) :
    Tendsto c cofinite (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let I := {i | ¬ dist (r i) 0 < ε}
  have hI : I.Finite := Metric.tendsto_nhds.mp hr ε hε
  have h : ∀ᶠ j in cofinite, ∀ i ∈ I, dist (a i j) 0 < ε :=
    (eventually_all_finite hI).mpr fun i _ ↦ Metric.tendsto_nhds.mp (ha i) ε hε
  filter_upwards [h] with j hj
  obtain ⟨i,hi⟩ := hc j
  rw [dist_zero_right,← hi]
  by_cases he : dist (r i) 0 < ε
  · rw [dist_zero_right] at he
    exact (hb i j).trans_lt he
  simpa only [dist_zero_right] using hj i he

theorem coeff_null (x : Restricted.Gauss n R) :
    Tendsto (fun i ↦ coeff i x.val) cofinite (𝓝 0) := by
  obtain ⟨x,rfl⟩ := Restricted.gaussEquiv.surjective x
  simp only [Restricted.coe_gaussEquiv]
  exact Restricted.null x

theorem disc_null (x : Series R) :
    Tendsto (fun k ↦ entry k x) cofinite (𝓝 0) := by
  rw [Nat.cofinite_eq_atTop]
  exact entry_null x

theorem single_null {A : Type} [NormedAddCommGroup A] {v : ℕ → A}
    (hv : Tendsto v cofinite (𝓝 0)) :
    Tendsto (fun μ : Fin 1 →₀ ℕ ↦ v (μ 0)) cofinite (𝓝 0) := by
  have h : Function.Injective (fun μ : Fin 1 →₀ ℕ ↦ μ 0) :=
    (Finsupp.uniqueEquiv (0 : Fin 1)).injective
  exact hv.comp h.tendsto_cofinite

def row (x : Restricted.Gauss n (Series R)) (k : ℕ) : Restricted.Gauss n R :=
  Restricted.gaussEquiv (Restricted.ofCoeff (fun i ↦ entry k (coeff i x.val))
    (squeeze_zero_norm (fun i ↦ entry_bound k _) (by simpa using (coeff_null x).norm)))

theorem coeff_row (x : Restricted.Gauss n (Series R)) (k : ℕ) (i : Fin n →₀ ℕ) :
    coeff i (row x k).val = entry k (coeff i x.val) := rfl

def forward (x : Restricted.Gauss n (Series R)) : Series (Restricted.Gauss n R) :=
  Restricted.ofCoeff (fun μ ↦ row x (μ 0)) (single_null (v := row x) (by
    refine swap_null (fun i k ↦ entry k (coeff i x.val)) _ _ (coeff_null x)
      (fun i ↦ disc_null _) (fun i k ↦ entry_bound k _) ?_
    intro k
    simpa only [coeff_row] using exists_norm_coeff_eq_norm (row x k)))

theorem forward_coeff (x : Restricted.Gauss n (Series R)) (i : Fin n →₀ ℕ) (k : ℕ) :
    coeff i (entry k (forward x)).val = entry k (coeff i x.val) := by
  change coeff i (row x ((Finsupp.single (0 : Fin 1) k) 0)).val = _
  rw [Finsupp.single_eq_same,coeff_row]

def col (y : Series (Restricted.Gauss n R)) (i : Fin n →₀ ℕ) : Series R :=
  Restricted.ofCoeff (fun μ ↦ coeff i (entry (μ 0) y).val)
    (single_null (v := fun k ↦ coeff i (entry k y).val)
      (squeeze_zero_norm (fun k ↦ norm_coeff_le_norm _ i) (by simpa using (disc_null y).norm)))

theorem entry_col (y : Series (Restricted.Gauss n R)) (i : Fin n →₀ ℕ) (k : ℕ) :
    entry k (col y i) = coeff i (entry k y).val := by
  change coeff i (entry ((Finsupp.single (0 : Fin 1) k) 0) y).val = _
  rw [Finsupp.single_eq_same]

def backward (y : Series (Restricted.Gauss n R)) : Restricted.Gauss n (Series R) :=
  Restricted.gaussEquiv (Restricted.ofCoeff (col y) (by
    refine swap_null (fun k i ↦ coeff i (entry k y).val) _ _ (disc_null y)
      (fun k ↦ coeff_null _) (fun k i ↦ norm_coeff_le_norm _ i) ?_
    intro i
    simpa only [entry_col] using exists_entry_norm (col y i)))

theorem backward_entry (y : Series (Restricted.Gauss n R)) (i : Fin n →₀ ℕ) (k : ℕ) :
    entry k (coeff i (backward y).val) = coeff i (entry k y).val :=
  entry_col y i k

theorem forward_add (x y : Restricted.Gauss n (Series R)) :
    forward (x+y) = forward x + forward y := by
  apply Disc.ext
  intro k
  apply Subtype.ext
  apply MvPowerSeries.ext
  intro i
  simp only [forward_coeff, Subring.coe_add, map_add]

theorem forward_mul (x y : Restricted.Gauss n (Series R)) :
    forward (x*y) = forward x * forward y := by
  apply Disc.ext
  intro k
  apply Subtype.ext
  apply MvPowerSeries.ext
  intro i
  rw [forward_coeff,Subring.coe_mul,MvPowerSeries.coeff_mul,map_sum,
    entry_mul, AddSubmonoidClass.coe_finsetSum,map_sum]
  simp only [entry_mul,Subring.coe_mul,MvPowerSeries.coeff_mul,forward_coeff]
  rw [Finset.sum_comm]

end Transpose

open Transpose

/-- Interchange the extra Tate variables and the distinguished disc variable.
The equivalence works without any completeness assumption. -/
def transpose (n : ℕ) (R : Type) [NormedCommRing R] [IsUltrametricDist R] :
    Restricted.Gauss n (Series R) ≃+* Series (Restricted.Gauss n R) where
  toFun := forward
  invFun := backward
  left_inv x := by
    apply Subtype.ext
    apply MvPowerSeries.ext
    intro i
    apply Disc.ext
    intro k
    rw [backward_entry,forward_coeff]
  right_inv y := by
    apply Disc.ext
    intro k
    apply Subtype.ext
    apply MvPowerSeries.ext
    intro i
    rw [forward_coeff,backward_entry]
  map_add' := forward_add
  map_mul' := forward_mul

theorem coeff_transpose (x : Restricted.Gauss n (Series R)) (i : Fin n →₀ ℕ) (k : ℕ) :
    coeff i (entry k (transpose n R x)).val = entry k (coeff i x.val) :=
  forward_coeff x i k

theorem entry_transpose_symm (y : Series (Restricted.Gauss n R)) (i : Fin n →₀ ℕ) (k : ℕ) :
    entry k (coeff i ((transpose n R).symm y).val) = coeff i (entry k y).val :=
  backward_entry y i k

theorem norm_transpose (x : Restricted.Gauss n (Series R)) : ‖transpose n R x‖ = ‖x‖ := by
  refine le_antisymm (Disc.norm_le fun k ↦ ?_) ?_
  · obtain ⟨i,hi⟩ := exists_norm_coeff_eq_norm (entry k (transpose n R x))
    rw [← hi,coeff_transpose]
    exact (entry_bound _ _).trans (norm_coeff_le_norm x i)
  obtain ⟨i,hi⟩ := exists_norm_coeff_eq_norm x
  rw [← hi]
  apply Disc.norm_le
  intro k
  rw [← coeff_transpose]
  exact (norm_coeff_le_norm _ i).trans (entry_bound _ _)

theorem isometry_transpose (n : ℕ) (R : Type) [NormedCommRing R] [IsUltrametricDist R] :
    Isometry (transpose n R) :=
  AddMonoidHomClass.isometry_of_norm _ norm_transpose

theorem entry_transpose_algebraMap (x : Series R) (k : ℕ) :
    entry k (transpose n R (algebraMap (Series R) _ x)) =
      algebraMap R (Restricted.Gauss n R) (entry k x) := by
  apply Subtype.ext
  apply MvPowerSeries.ext
  intro i
  rw [coeff_transpose, MvPowerSeries.coe_algebraMap_isRestrictedSubring,
    MvPowerSeries.coe_algebraMap_isRestrictedSubring, MvPowerSeries.coeff_C,
    MvPowerSeries.coeff_C]
  split <;> simp

theorem transpose_X (n : ℕ) (R : Type) [NormedCommRing R] [IsUltrametricDist R] :
    transpose n R (algebraMap (Series R) _ X) = X := by
  apply Disc.ext
  intro k
  rw [entry_transpose_algebraMap,entry_X,entry_X]
  split <;> simp

theorem coeff_transpose_symm_C (x : Restricted.Gauss n R) (i : Fin n →₀ ℕ) :
    coeff i ((transpose n R).symm (C x)).val = C (coeff i x.val) := by
  apply Disc.ext
  intro k
  rw [entry_transpose_symm,entry_C,entry_C]
  split <;> simp

theorem isometry_C : Isometry (C (R := R)) :=
  AddMonoidHomClass.isometry_of_norm _ norm_C

theorem transpose_C (x : Restricted.Gauss n R) :
    transpose n R (Restricted.gaussMap n C isometry_C.continuous x) = C x := by
  apply (transpose n R).symm.injective
  rw [RingEquiv.symm_apply_apply]
  apply Subtype.ext
  apply MvPowerSeries.ext
  intro i
  rw [coeff_transpose_symm_C, Restricted.gaussMap_coe, MvPowerSeries.coeff_map]

variable {S : Type} [NormedCommRing S] [IsUltrametricDist S] (f : R →+* S) (hf : Continuous f)

theorem continuous_discMap : Continuous (Restricted.map 1 f hf) := by
  have h (A : Type) [NormedCommRing A] [IsUltrametricDist A] :
      Isometry (Restricted.gaussEquiv : Series A ≃+* Restricted.Gauss 1 A) :=
    AddMonoidHomClass.isometry_of_norm _ norm_gauss
  apply (h S).isUniformInducing.isInducing.continuous_iff.mpr
  exact ((Restricted.continuous_gaussMap 1 f hf).comp (h R).continuous).congr
    (fun x ↦ Restricted.gaussMap_apply f hf x)

/-- Exchange commutes with continuous base change on the coefficient ring. -/
theorem transpose_map (x : Restricted.Gauss n (Series R)) :
    transpose n S (Restricted.gaussMap n (Restricted.map 1 f hf) (continuous_discMap f hf) x) =
      Restricted.map 1 (Restricted.gaussMap n f hf) (Restricted.continuous_gaussMap n f hf)
        (transpose n R x) := by
  apply Disc.ext
  intro k
  apply Subtype.ext
  apply MvPowerSeries.ext
  intro i
  rw [coeff_transpose, Restricted.gaussMap_coe, MvPowerSeries.coeff_map]
  change f (entry k (coeff i x.val)) =
    coeff i (Restricted.gaussMap n f hf (entry k (transpose n R x))).val
  rw [Restricted.gaussMap_coe,MvPowerSeries.coeff_map,coeff_transpose]

end ScottishThirty.Disc
end
