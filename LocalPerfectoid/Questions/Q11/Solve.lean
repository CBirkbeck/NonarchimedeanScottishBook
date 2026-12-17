module

public import LocalPerfectoid.Questions.Q11.Contract
public import LocalPerfectoid.Questions.Q11.Cramer

/-! # Finite determination of bounded coordinate equations

We retain all monomials with a large coefficient in any column or in
the target. Adding π times the identity as auxiliary columns gives
a unit minor and absorbs the error in a bounded approximate solution.
The exact bounded solutions on Cramer charts yield approximate solutions
for *all* monomials, including those outside the finite matrix.
-/

@[expose] public section
noncomputable section
namespace ScottishEleven.Refine

open TauCeti TauCeti.Huber _root_.MvPowerSeries TauCeti.MvPowerSeries Filter
open scoped Topology

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {A B : Type} [NormedCommRing A] [IsUltrametricDist A]
    [NormedCommRing B] [IsUltrametricDist B]
    {m : ℕ} {J : Type} {π : K}

abbrev Exp (m : ℕ) := Fin m →₀ ℕ
abbrev row (f : Disc A m) (d : Exp m) := coeff d f.val

theorem row_sub (f g : Disc A m) (d : Exp m) :
    row (f - g) d = row f d - row g d := map_sub (coeff d) f.val g.val

theorem row_sum [Fintype J] (f : J → Disc A m) (c : J → A) (d : Exp m) :
    row (∑ j, c j • f j) d = ∑ j, c j * row (f j) d := by
  change coeff d ((Disc A m).subtype (∑ j, c j • f j)) = _
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Subring.subtype_apply, coe_smul_isRestrictedSubring, coeff_smul]

theorem row_zero (d : Exp m) : row (0 : Disc A m) d = 0 := map_zero (coeff d)

variable [NormedAlgebra K A] [CompleteSpace A] [NormedAlgebra K B] [CompleteSpace B]

omit [CompleteSpace A] [CompleteSpace B] [IsUltrametricDist K] [CompleteSpace K] in
theorem row_smul (x : K) (f : Disc A m) (d : Exp m) :
    row (x • f) d = x • row f d := by
  unfold row
  rw [coe_smul_isRestrictedSubring]
  rfl

omit [IsUltrametricDist K] [CompleteSpace K] [CompleteSpace A] [CompleteSpace B] in
theorem row_change (φ : A →ₐ[K] B) (hφ : Continuous φ) (f : Disc A m) (d : Exp m) :
    row (change φ hφ m f) d = φ (row f d) :=
  coeff_restrictedMapOfContinuous (φ := φ.toRingHom) hφ _ _

omit [IsUltrametricDist K] [CompleteSpace K] [CompleteSpace A] [CompleteSpace B] in
theorem row_error [Fintype J] (φ : A →ₐ[K] B) (hφ : Continuous φ) (x : Disc A m)
    (f : J → Disc A m) (c : J → B) (d : Exp m) :
    row (change φ hφ m x - ∑ j, c j • change φ hφ m (f j)) d =
    φ (row x d) - ∑ j, c j * φ (row (f j) d) := by
  simp only [row_sub, row_sum, row_change]

omit [CompleteSpace A] [IsUltrametricDist A] [IsUltrametricDist K] [CompleteSpace K] in
theorem bounded_small (hπ : π ≠ 0) {a : A} (ha : ‖a‖ ≤ ‖π‖) : IsPowerBounded (π⁻¹ • a) := by
  apply IsPowerBounded.of_norm_le_one
  rwa [norm_smul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr hπ), mul_one]

omit [CompleteSpace A] [IsUltrametricDist K] [CompleteSpace K] in
omit [NormedAlgebra K A] in
theorem finite_rows (hπ : π ≠ 0) (f : Disc A m) : {d | ¬‖row f d‖ ≤ ‖π‖}.Finite := by
    have h : ∀ᶠ d in cofinite, ‖row f d‖ ≤ ‖π‖ := by
      have hv := (decay f).norm
      rw [norm_zero] at hv
      exact hv.eventually (ge_mem_nhds (norm_pos_iff.mpr hπ))
    exact h

def augmented (f : J → Disc A m) (π : K) (S : Finset (Exp m)) : J ⊕ ↥S → ↥S → A :=
  Sum.elim (fun j i ↦ row (f j) i) (fun k i ↦ if k = i then algebraMap K A π else 0)

omit [CompleteSpace A] [IsUltrametricDist K] [CompleteSpace K] in
theorem aug_unit (f : J → Disc A m) (hπ : π ≠ 0) (S : Finset (Exp m)) :
    IsUnit (square (augmented f π S) Sum.inr).det := by
  rw [show square (augmented f π S) Sum.inr =
    Matrix.diagonal (fun _ ↦ algebraMap K A π) from by
      ext i j; simp [square, augmented, Matrix.diagonal_apply, eq_comm], Matrix.det_diagonal]
  rw [Finset.prod_const]
  exact ((isUnit_iff_ne_zero.mpr hπ).map (algebraMap K A)).pow _

omit [CompleteSpace A] in
theorem aug_cover [Fintype J] (hπ : π ≠ 0)
    (hB : IsAffinoidAlgebra K B) (φ : A →ₐ[K] B) (hφ : Continuous φ)
    (x : Disc A m) (f : J → Disc A m) (c : J → B) (hc : ∀ j, IsPowerBounded (c j))
    (he : ‖change φ hφ m x - ∑ j, c j • change φ hφ m (f j)‖ < ‖π‖)
    (S : Finset (Exp m)) (p : MaximalSpectrum B) :
    ∃ w : ↥S → J ⊕ ↥S, hB.maximalSpectrumComap φ p ∈
      chart K (augmented f π S) (fun i ↦ row x i) Sum.inr w := by
  let g := change φ hφ m x - ∑ j, c j • change φ hφ m (f j)
  let v := fun i : ↥S ↦ π⁻¹ • row g i
  refine chart_covers _ _ _ (aug_unit f hπ S) hB φ (Sum.elim c v) ?_ ?_ p
  · rintro (j | i)
    · exact hc j
    exact bounded_small hπ ((norm_coeff_le_norm g i).trans he.le)
  intro i
  rw [Fintype.sum_sum_type]
  simp only [augmented, Sum.elim_inr, Sum.elim_inl, apply_ite φ, φ.commutes, map_zero,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [mul_comm (v i), ← Algebra.smul_def]
  dsimp [v, g]
  rw [smul_inv_smul₀ hπ, row_error, add_sub_cancel]

omit [CompleteSpace A] in
theorem pb_sum [Fintype J] (a : J → A) (ha : ∀ j, IsPowerBounded (a j)) :
    IsPowerBounded (∑ j, a j) :=
  mem_powerBoundedSubring.mp <| (powerBoundedSubring A).sum_mem
    (fun j _ ↦ mem_powerBoundedSubring.mpr (ha j))

def pad {I R : Type} [Zero R] (f : J → R) : J ⊕ I → R := Sum.elim f 0

omit [CompleteSpace A] [IsUltrametricDist K] [CompleteSpace K] in
theorem aug_error (hπ : π ≠ 0) (f : J → Disc A m) (S : Finset (Exp m)) (i : ↥S)
    (j : J ⊕ ↥S) :
    IsPowerBounded (π⁻¹ • (augmented f π S j i - row (pad f j) i)) := by
  cases j with
  | inl j => simp [augmented, pad, isPowerBounded_zero]
  | inr k =>
    change IsPowerBounded (π⁻¹ • ((if k = i then algebraMap K A π else 0) -
      row (0 : Disc A m) i))
    rw [row_zero, sub_zero]
    split
    · rw [Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hπ, map_one]
      exact isPowerBounded_one
    rw [smul_zero]
    exact isPowerBounded_zero

omit [CompleteSpace A] [IsUltrametricDist K] [CompleteSpace K] [NormedAlgebra K A] in
theorem truncate [Fintype J] (hπ : π ≠ 0) (x : Disc A m) (f : J → Disc A m) :
    ∃ S : Finset (Exp m), ∀ d ∉ S,
      ‖row x d‖ ≤ ‖π‖ ∧ ∀ j : J ⊕ ↥S, ‖row (pad f j) d‖ ≤ ‖π‖ := by
  classical
  have hs := (finite_rows hπ x).union (Set.finite_iUnion fun j ↦ finite_rows hπ (f j))
  refine ⟨hs.toFinset, fun d hd ↦ ?_⟩
  simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion,
    not_or, not_not, not_exists] at hd
  refine ⟨hd.1, ?_⟩
  rintro (j | i)
  · exact hd.2 j
  change ‖row (0 : Disc A m) d‖ ≤ _
  rw [row_zero, norm_zero]
  exact norm_nonneg _

theorem aug_solve [IsNoetherianRing A] (hπ : π ≠ 0) (x : Disc A m) (f : J → Disc A m)
    (S : Finset (Exp m)) (hs : ∀ d ∉ S,
      ‖row x d‖ ≤ ‖π‖ ∧ ∀ j : J ⊕ ↥S, ‖row (pad f j) d‖ ≤ ‖π‖)
    (w : ↥S → J ⊕ ↥S) (hB : IsAffinoidAlgebra K B) (φ : A →ₐ[K] B)
    (h : Set.range (hB.maximalSpectrumComap φ) ⊆
      chart K (augmented f π S) (fun i ↦ row x i) Sum.inr w) :
    ∃ c : ↥S → B, (∀ i, IsPowerBounded (c i)) ∧ ∀ d, IsPowerBounded (row
      (π⁻¹ • (change φ (hB.continuous_algHom φ) m x -
      ∑ i, c i • change φ (hB.continuous_algHom φ) m (pad f (w i)))) d) := by
  obtain ⟨c, hc, he⟩ := chart_solve _ _ _ _ hB φ h
  refine ⟨c, hc, fun d ↦ ?_⟩
  rw [row_smul, row_error]
  by_cases hd : d ∈ S
  · have he' : φ (row x d) = ∑ i, c i * φ (augmented f π S (w i) ⟨d, hd⟩) := he ⟨d, hd⟩
    rw [he', ← Finset.sum_sub_distrib, Finset.smul_sum]
    refine pb_sum _ fun i ↦ ?_
    rw [← mul_sub, ← map_sub, ← mul_smul_comm, ← map_smul]
    exact (hc i).mul (hB.isPowerBounded_map φ (aug_error hπ f S ⟨d, hd⟩ (w i)))
  obtain ⟨hx, he'⟩ := hs d hd
  rw [smul_sub, ← map_smul, Finset.smul_sum]
  refine mem_powerBoundedSubring.mp <| (powerBoundedSubring B).sub_mem
    (mem_powerBoundedSubring.mpr (hB.isPowerBounded_map φ (bounded_small hπ hx)))
    (mem_powerBoundedSubring.mpr ?_)
  refine pb_sum _ fun i ↦ ?_
  rw [← mul_smul_comm, ← map_smul]
  exact (hc i).mul (hB.isPowerBounded_map φ (bounded_small hπ (he' _)))

end ScottishEleven.Refine
end
