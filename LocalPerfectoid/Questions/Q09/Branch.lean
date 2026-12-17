module

public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.RingTheory.Polynomial.GaussNorm
public import Mathlib.Algebra.Order.Hom.RingNorm
public import Mathlib.Algebra.Order.Ring.IsNonarchimedean

/-!
# Integral projections for branch cutting

For a polynomial with a coefficient equal to one, consecutive maximal minors of
the multiplication matrix already generate the unit ideal. Reduction at any maximal
ideal gives a triangular minor starting at the first nonvanishing coefficient.
The resulting adjugate formula splits multiplication in bounded degrees, after
arbitrary change of scalars, with integral entries.
-/

@[expose] public section
noncomputable section
namespace ScottishNine.Branch

open Matrix Polynomial

variable {R S : Type*} [CommRing R] [CommRing S] {N k : ℕ}

/-- The square block starting at row j of multiplication by P on degrees below N. -/
def block (P : R[X]) (N j : ℕ) : Matrix (Fin N) (Fin N) R :=
  Matrix.of fun i t ↦ if t.val ≤ j + i.val then P.coeff (j + i.val - t.val) else 0

theorem block_map (P : R[X]) (φ : R →+* S) (N j : ℕ) :
    φ.mapMatrix (block P N j) = block (P.map φ) N j := by
  ext i t
  simp [block, apply_ite φ]

theorem det_block (P : R[X]) (N j : ℕ) (hj : ∀ t < j, P.coeff t = 0) :
    (block P N j).det = P.coeff j ^ N := by
  have ht : (block P N j).IsLowerTriangular := by
    intro i t h
    change i.val < t.val at h
    simp only [block, Matrix.of_apply]
    split
    · exact hj _ (by omega)
    · rfl
  rw [det_of_isLowerTriangular _ ht]
  simp [block]

theorem weights (P : R[X]) (N : ℕ) (hk : P.coeff k = 1) :
    ∃ w : Fin (k + 1) → R, ∑ j, w j * (block P N j.val).det = 1 := by
  classical
  let a : Fin (k + 1) → R := fun j ↦ (block P N j.val).det
  apply (Ideal.mem_span_range_iff_exists_fun (v := a)).mp
  by_contra h
  obtain ⟨I, hI, hi⟩ := Ideal.exists_le_maximal (Ideal.span (Set.range a))
    (fun he ↦ h (he.symm ▸ Submodule.mem_top))
  let φ := Ideal.Quotient.mk I
  have he : ∃ j, (P.map φ).coeff j ≠ 0 := ⟨k, by simp [hk]⟩
  let j := Nat.find he
  have hj : j ≤ k := Nat.find_min' he (by simp [hk])
  let t : Fin (k + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  have ht : φ (a t) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (hi (Ideal.subset_span (Set.mem_range_self t)))
  change φ (block P N j).det = 0 at ht
  rw [RingHom.map_det, block_map, det_block _ _ _
    (fun i hi ↦ not_not.mp (Nat.find_min he hi))] at ht
  exact pow_ne_zero _ (Nat.find_spec he) ht

/-- The consecutive coefficients of a polynomial product. -/
theorem slice_mul (P q : R[X]) (j : ℕ) (hq : q.degree < N) :
    (fun i : Fin N ↦ (P * q).coeff (j + i.val)) =
      block P N j *ᵥ (fun i ↦ q.coeff i.val) := by
  have e : (∑ i : Fin N, C (q.coeff i.val) * X ^ i.val) = q :=
    (Polynomial.sum_fin (fun i c ↦ C c * X ^ i) (by simp) hq).trans q.sum_C_mul_X_pow_eq
  funext i
  conv_lhs => rw [← e, Finset.mul_sum, finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro t _
  change (P * (C (q.coeff t.val) * X ^ t.val)).coeff (j + i.val) =
    block P N j i t * q.coeff t.val
  rw [← mul_assoc, coeff_mul_X_pow', coeff_mul_C]
  simp [block, ite_mul]

/-- Linear combination of the adjugates. The coefficients are computed in R and
mapped to S, rather than chosen independently on each fibre. -/
def solve (P : R[X]) (N : ℕ) (w : Fin (k + 1) → R) (φ : R →+* S) :
    S[X] →ₗ[S] (Fin N → S) where
  toFun h := ∑ j, φ (w j) • (φ.mapMatrix (block P N j.val).adjugate *ᵥ
    (fun i : Fin N ↦ h.coeff (j.val + i.val)))
  map_add' h g := by
    simp only [coeff_add, ← Pi.add_def, mulVec_add, smul_add, Finset.sum_add_distrib]
  map_smul' a h := by
    simp only [AddMonoidAlgebra.coeff_smul_apply, RingHom.id_apply, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Pi.smul_def, mulVec_smul, smul_comm]

theorem solve_mul (P : R[X]) (w : Fin (k + 1) → R)
    (hw : ∑ j, w j * (block P N j.val).det = 1)
    (φ : R →+* S) (q : S[X]) (hq : q.degree < N) :
    solve P N w φ (P.map φ * q) = (fun i ↦ q.coeff i.val) := by
  have he := congrArg φ hw
  simp only [map_sum, map_mul, map_one, RingHom.map_det, block_map] at he
  simp only [solve, LinearMap.coe_mk, AddHom.coe_mk, slice_mul _ q _ hq, RingHom.map_adjugate,
    block_map, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, smul_smul]
  rw [← Finset.sum_smul, he, one_smul]

/-- A universal integral left inverse to multiplication by P on degrees below N. -/
def inverse (P : R[X]) (N : ℕ) (w : Fin (k + 1) → R) (φ : R →+* S) :
    S[X] →ₗ[S] S[X] :=
  (degreeLT S N).subtype.comp ((degreeLTEquiv S N).symm.toLinearMap.comp (solve P N w φ))

theorem inverse_lt (P : R[X]) (N : ℕ) (w : Fin (k + 1) → R) (φ : R →+* S) (h : S[X]) :
    (inverse P N w φ h).degree < N :=
  mem_degreeLT.mp ((degreeLTEquiv S N).symm (solve P N w φ h)).property

theorem inverse_mul (P : R[X]) (w : Fin (k + 1) → R)
    (hw : ∑ j, w j * (block P N j.val).det = 1)
    (φ : R →+* S) (q : S[X]) (hq : q.degree < N) :
    inverse P N w φ (P.map φ * q) = q := by
  change ((degreeLTEquiv S N).symm (solve P N w φ (P.map φ * q))).val = q
  rw [solve_mul P w hw φ q hq]
  exact congrArg Subtype.val ((degreeLTEquiv S N).symm_apply_apply ⟨q, mem_degreeLT.mpr hq⟩)

theorem inverse_coeff (P : R[X]) (N : ℕ) (w : Fin (k + 1) → R) (φ : R →+* S)
    (h : S[X]) (i : Fin N) :
    (inverse P N w φ h).coeff i.val =
      ∑ j, φ (w j) * ∑ t : Fin N,
        φ ((block P N j.val).adjugate i t) * h.coeff (j.val + t.val) := by
  have he := congrFun ((degreeLTEquiv S N).apply_symm_apply (solve P N w φ h)) i
  change (inverse P N w φ h).coeff i.val = solve P N w φ h i at he
  rw [he]
  simp only [solve, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, mulVec, dotProduct]
  rfl

theorem inverse_map {T : Type*} [CommRing T] (P : R[X]) (N : ℕ) (w : Fin (k + 1) → R)
    (φ : R →+* S) (ψ : S →+* T) (h : S[X]) :
    (inverse P N w φ h).map ψ = inverse P N w (ψ.comp φ) (h.map ψ) := by
  ext i
  rw [coeff_map]
  by_cases hi : i < N
  · let t : Fin N := ⟨i, hi⟩
    rw [show i = t.val from rfl, inverse_coeff, inverse_coeff]
    simp only [_root_.map_sum, _root_.map_mul, RingHom.comp_apply, coeff_map]
  · have he := WithBot.coe_le_coe.mpr (not_lt.mp hi)
    rw [coeff_eq_zero_of_degree_lt ((inverse_lt ..).trans_le he),
      coeff_eq_zero_of_degree_lt ((inverse_lt ..).trans_le he), map_zero]

/-- A projection along the truncated polynomial multiples. Its formula works
on arbitrary inputs and only uses coefficients below k + N. -/
def project (P : R[X]) (N : ℕ) (w : Fin (k + 1) → R) (φ : R →+* S) : S[X] →ₗ[S] S[X] :=
  LinearMap.id - (LinearMap.mul S S[X] (P.map φ)).comp (inverse P N w φ)

theorem project_apply (P : R[X]) (N : ℕ) (w : Fin (k + 1) → R) (φ : R →+* S) (h : S[X]) :
    project P N w φ h = h - P.map φ * inverse P N w φ h := rfl

theorem project_map {T : Type*} [CommRing T] (P : R[X]) (N : ℕ) (w : Fin (k + 1) → R)
    (φ : R →+* S) (ψ : S →+* T) (h : S[X]) :
    (project P N w φ h).map ψ = project P N w (ψ.comp φ) (h.map ψ) := by
  rw [project_apply, project_apply, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_map,
    inverse_map]

theorem project_sub_mul (P : R[X]) (w : Fin (k + 1) → R)
    (hw : ∑ j, w j * (block P N j.val).det = 1)
    (φ : R →+* S) (h q : S[X]) (hq : q.degree < N) :
    project P N w φ (h - P.map φ * q) = project P N w φ h := by
  rw [_root_.map_sub, project_apply _ _ _ _ (P.map φ * q), inverse_mul P w hw φ q hq,
    sub_self, sub_zero]

theorem project_idem (P : R[X]) (w : Fin (k + 1) → R)
    (hw : ∑ j, w j * (block P N j.val).det = 1) (φ : R →+* S) (h : S[X]) :
    project P N w φ (project P N w φ h) = project P N w φ h :=
  project_sub_mul P w hw φ h _ (inverse_lt ..)

section Bounds

variable {F : Type*} [FunLike F S ℝ] [RingSeminormClass F S ℝ] {v : F}

theorem coeff_le (v : F) (h : S[X]) (i : ℕ) : v (h.coeff i) ≤ h.gaussNorm v 1 := by
  simpa using h.le_gaussNorm v zero_le_one i

theorem gauss_le (v : F) (h : S[X]) {c : ℝ} (hc : ∀ i, v (h.coeff i) ≤ c) :
    h.gaussNorm v 1 ≤ c := by
  obtain ⟨i, hi⟩ := h.exists_eq_gaussNorm v 1
  simpa only [hi, one_pow, mul_one] using hc i

private theorem sum_le {ι : Type*} {s : Finset ι} {g : ι → S} {c : ℝ}
    (hna : IsNonarchimedean v) (hc : 0 ≤ c) (h : ∀ i ∈ s, v (g i) ≤ c) :
    v (∑ i ∈ s, g i) ≤ c := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using hc
  obtain ⟨i, hi, he⟩ := hna.finset_image_add_of_nonempty g hs
  exact he.trans (h i hi)

private theorem mul_le {x y : S} {c : ℝ} (hx : v x ≤ 1) (hy : v y ≤ c) :
    v (x * y) ≤ c :=
  (map_mul_le_mul v x y).trans ((mul_le_of_le_one_left (apply_nonneg v y) hx).trans hy)

/-- The integral left inverse is contractive for every nonarchimedean
ring seminorm bounded by one on the image of R. -/
theorem inverse_le (P : R[X]) (N : ℕ) (w : Fin (k + 1) → R) (φ : R →+* S)
    (hna : IsNonarchimedean v) (hv : ∀ x, v (φ x) ≤ 1) (h : S[X]) :
    (inverse P N w φ h).gaussNorm v 1 ≤ h.gaussNorm v 1 := by
  have hc := h.gaussNorm_nonneg v zero_le_one
  apply gauss_le
  intro i
  by_cases hi : i < N
  · let t : Fin N := ⟨i, hi⟩
    rw [show i = t.val from rfl, inverse_coeff]
    exact sum_le hna hc fun _ _ ↦ mul_le (hv _) (sum_le hna hc fun _ _ ↦
      mul_le (hv _) (coeff_le v h _))
  · rw [coeff_eq_zero_of_degree_lt ((inverse_lt ..).trans_le
      (WithBot.coe_le_coe.mpr (not_lt.mp hi))), map_zero]
    exact hc

theorem product_le (P : R[X]) (φ : R →+* S)
    (hna : IsNonarchimedean v) (hv : ∀ x, v (φ x) ≤ 1) (h : S[X]) :
    (P.map φ * h).gaussNorm v 1 ≤ h.gaussNorm v 1 := by
  apply gauss_le
  intro i
  rw [coeff_mul]
  apply sum_le hna (h.gaussNorm_nonneg v zero_le_one)
  intro j _
  rw [coeff_map]
  exact mul_le (hv _) (coeff_le v h _)

/-- Multiplication is isometric for every such seminorm when P has a coefficient one.
No multiplicativity of the seminorm or spectral formula is required. -/
theorem product_eq (P : R[X]) (hk : P.coeff k = 1) (φ : R →+* S)
    (hna : IsNonarchimedean v) (hv : ∀ x, v (φ x) ≤ 1) (h : S[X]) :
    (P.map φ * h).gaussNorm v 1 = h.gaussNorm v 1 := by
  obtain ⟨w, hw⟩ := weights P (h.natDegree + 1) hk
  have hh : h.degree < ↑(h.natDegree + 1) :=
    degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _))
  refine le_antisymm (product_le P φ hna hv h) ?_
  have h' := inverse_le P (h.natDegree + 1) w φ hna hv (P.map φ * h)
  rwa [inverse_mul P w hw φ h hh] at h'

theorem project_contractive (P : R[X]) (N : ℕ) (w : Fin (k + 1) → R) (φ : R →+* S)
    (hna : IsNonarchimedean v) (hv : ∀ x, v (φ x) ≤ 1) (h : S[X]) :
    (project P N w φ h).gaussNorm v 1 ≤ h.gaussNorm v 1 := by
  have hq := (product_le P φ hna hv (inverse P N w φ h)).trans (inverse_le P N w φ hna hv h)
  apply gauss_le
  intro i
  rw [project_apply, coeff_sub, sub_eq_add_neg]
  apply (hna _ _).trans
  rw [map_neg_eq_map]
  exact max_le (coeff_le v h _) ((coeff_le _ _ _).trans hq)

/-- Best approximation by multiples with quotient of degree below N, simultaneously
in every fibre and every valued extension thereof. -/
theorem project_le (P : R[X]) (w : Fin (k + 1) → R)
    (hw : ∑ j, w j * (block P N j.val).det = 1)
    (φ : R →+* S) (hna : IsNonarchimedean v) (hv : ∀ x, v (φ x) ≤ 1)
    (h q : S[X]) (hq : q.degree < N) :
    (project P N w φ h).gaussNorm v 1 ≤ (h - P.map φ * q).gaussNorm v 1 := by
  rw [← project_sub_mul P w hw φ h q hq]
  exact project_contractive P N w φ hna hv _

end Bounds
end ScottishNine.Branch
end
