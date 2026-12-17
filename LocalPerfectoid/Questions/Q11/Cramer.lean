module

public import TauCeti.RingTheory.Affinoid.Subdomain.Rational.Basis
public import TauCeti.RingTheory.Affinoid.PowerBounded
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! # Bounded solutions of finite linear systems on rational domains

A finite matrix with a unit minor has finitely many Cramer charts.
Each chart is rational and supports a bounded solution. A solution
with power-bounded entries after any affinoid map puts its whole image
in the union of these charts, by choosing a maximal minor at each point.
-/

@[expose] public section
noncomputable section
namespace ScottishEleven.Refine

open TauCeti TauCeti.Huber Matrix

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {A : Type} [CommRing A] [Algebra K A]
    {B : Type} [NormedCommRing B] [IsUltrametricDist B] [CompleteSpace B] [NormedAlgebra K B]
    {I J : Type} [Fintype I] [DecidableEq I]

omit [IsUltrametricDist B] [CompleteSpace B] in
theorem point_sum (hB : IsAffinoidAlgebra K B) (x : MaximalSpectrum B)
    (s : Finset J) (a : J → B) {r : ℝ} (hr : 0 ≤ r) (ha : ∀ j, pointNorm K x (a j) ≤ r) :
    pointNorm K x (∑ j ∈ s, a j) ≤ r := by
  classical
  induction s using Finset.induction_on with
  | empty => rwa [Finset.sum_empty, pointNorm_zero]
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (hB.pointNorm_add_le x _ _).trans (max_le (ha j) ih)

def square (F : J → I → A) (w : I → J) : Matrix I I A :=
  Matrix.of fun i j ↦ F (w j) i

theorem replace (F : J → I → A) (w : I → J) (j : J) (i : I) :
    (square F w).cramer (F j) i = (square F (Function.update w i j)).det := by
  rw [cramer_apply]
  congr 1
  ext a b
  by_cases h : b = i
  · subst b; simp [square]
  simp [square, h]

omit [IsUltrametricDist K] [CompleteSpace K] [IsUltrametricDist B] [CompleteSpace B] in
theorem cramer_map (F : J → I → A) (w : I → J) (d : I → A)
    (φ : A →ₐ[K] B) (i : I) :
    φ ((square F w).cramer d i) =
      (φ.mapMatrix (square F w)).cramer (φ ∘ d) i := by
  rw [cramer_apply, φ.map_det, cramer_apply]
  congr 1
  ext a b
  by_cases h : b = i
  · subst b; simp
  simp [h]

variable (K) in
def chart (F : J → I → A) (d : I → A) (w₀ w : I → J) : Set (MaximalSpectrum A) :=
  {x | pointNorm K x (square F w).det ≠ 0 ∧
    pointNorm K x (square F w₀).det ≤ pointNorm K x (square F w).det ∧
    ∀ i, pointNorm K x ((square F w).cramer d i) ≤ pointNorm K x (square F w).det}

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem chart_rational (F : J → I → A) (d : I → A) (w₀ w : I → J)
    (h₀ : IsUnit (square F w₀).det) : IsRationalDomain K (chart K F d w₀ w) := by
  let e := Fintype.equivFin (Option I)
  let a := fun i : Option I ↦ i.elim (square F w₀).det ((square F w).cramer d)
  apply isRationalDomain_iff.mpr
  refine ⟨_, (square F w).det, a ∘ e.symm, ?_, ?_⟩
  · refine Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Set.mem_insert_of_mem _ ?_)) h₀
    exact ⟨e none, by simp [a]⟩
  ext x
  rw [mem_rationalDomain]
  change (_ ∧ _ ∧ _) ↔ _
  refine and_congr_right fun _ ↦ ⟨fun h i ↦ ?_, fun h ↦ ⟨?_, ?_⟩⟩
  · change pointNorm K x (a (e.symm i)) ≤ _
    cases e.symm i with
    | none => exact h.1
    | some j => exact h.2 j
  · simpa [a] using h (e none)
  intro i
  simpa [a] using h (e (some i))

theorem chart_covers [Fintype J] (F : J → I → A) (d : I → A) (w₀ : I → J)
    (h₀ : IsUnit (square F w₀).det) (hB : IsAffinoidAlgebra K B) (φ : A →ₐ[K] B)
    (c : J → B) (hc : ∀ j, IsPowerBounded (c j))
    (he : ∀ i, φ (d i) = ∑ j, c j * φ (F j i)) (x : MaximalSpectrum B) :
    ∃ w : I → J, hB.maximalSpectrumComap φ x ∈ chart K F d w₀ w := by
  classical
  let r (w : I → J) := pointNorm K x (φ (square F w).det)
  obtain ⟨w, _, hw⟩ := Finset.exists_max_image Finset.univ r ⟨w₀, Finset.mem_univ _⟩
  have hm (w' : I → J) := hw w' (Finset.mem_univ _)
  have hn := hB.isUnit_iff_forall_pointNorm_ne_zero.mp (h₀.map φ) x
  have hp : 0 < r w := ((pointNorm_nonneg _).lt_of_ne hn.symm).trans_le (hm w₀)
  refine ⟨w, ?_⟩
  simp only [chart, Set.mem_ofPred_eq, hB.pointNorm_maximalSpectrumComap]
  refine ⟨hp.ne', hm w₀, fun i ↦ ?_⟩
  have hd : φ ∘ d = ∑ j, c j • (φ ∘ F j) := by
    ext k
    simp only [Function.comp_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, he]
  rw [cramer_map, hd, map_sum, Finset.sum_apply]
  refine point_sum hB x _ _ hp.le fun j ↦ ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, hB.pointNorm_mul, ← cramer_map, replace]
  exact (mul_le_of_le_one_left (pointNorm_nonneg _)
    (hB.isPowerBounded_iff_forall_pointNorm_le_one.mp (hc j) x)).trans (hm _)

theorem chart_solve (F : J → I → A) (d : I → A) (w₀ w : I → J)
    (hB : IsAffinoidAlgebra K B) (φ : A →ₐ[K] B)
    (h : Set.range (hB.maximalSpectrumComap φ) ⊆ chart K F d w₀ w) :
    ∃ c : I → B, (∀ i, IsPowerBounded (c i)) ∧ ∀ k, φ (d k) = ∑ i, c i * φ (F (w i) k) := by
  have h' (x : MaximalSpectrum B) := h (Set.mem_range_self x)
  simp only [chart, Set.mem_ofPred_eq, hB.pointNorm_maximalSpectrumComap] at h'
  let M := square F w
  have hu : IsUnit (φ M.det) := hB.isUnit_iff_forall_pointNorm_ne_zero.mpr fun x ↦ (h' x).1
  let v := (↑hu.unit⁻¹ : B)
  have hv : v * φ M.det = 1 := hu.val_inv_mul
  refine ⟨fun i ↦ v * φ (M.cramer d i), fun i ↦ ?_, fun k ↦ ?_⟩
  · rw [hB.isPowerBounded_iff_forall_pointNorm_le_one]
    intro x
    rw [hB.pointNorm_mul]
    exact (mul_le_mul_of_nonneg_left ((h' x).2.2 i) (pointNorm_nonneg _)).trans
      (by rw [← hB.pointNorm_mul]; change pointNorm K x (v * φ M.det) ≤ _; rw [hv, pointNorm_one])
  have eq := congrFun (M.mulVec_cramer d) k
  change ∑ i, F (w i) k * M.cramer d i = M.det * d k at eq
  calc
    _ = v * φ (M.det * d k) := by rw [map_mul, ← mul_assoc, hv, one_mul]
    _ = _ := by
      rw [← eq, map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, mul_comm (φ (F (w i) k)), mul_assoc]

end ScottishEleven.Refine
end
