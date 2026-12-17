module

public import LocalPerfectoid.Questions.Q09.BranchQuotient
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.RationalSubset.Basic
public import TauCeti.RingTheory.Valuation.Continuous.TopologicallyNilpotent

/-! # Simultaneous normalization of finitely many branch polynomials

One rational neighbourhood suffices for any finite family, including a
prescribed condition of invertibility on the base. A unit among the
numerators ensures admissibility even for nonmaximal supports. The
normalization is universal for homomorphisms realizing the rational bounds.
-/

@[expose] public section
noncomputable section
namespace ScottishNine.Branch
open Polynomial TauCeti TauCeti.Huber TauCeti.ValuationSpectrum Topology

variable {A : Type*} [CommRing A] [TopologicalSpace A]
  [IsTopologicalRing A] [IsTateRing A] {Ap : Subring A}
  (x : spa Ap) {ι : Type*} [Fintype ι] (F : ι → A[X])

/-- A single presentation making a prescribed element invertible and
normalizing each of finitely many polynomials by a coefficient. -/
theorem neighbourhood (P : PairOfDefinition A)
    (hne : ∀ i, ∃ j, x.val.valuation ((F i).coeff j) ≠ 0)
    {d : A} (hd : x.val.valuation d ≠ 0) :
    ∃ (U : P.Presentation) (k : ι → ℕ), x.val ∈ rationalSubset Ap U.num U.den ∧
      Ideal.span (U.num : Set A) = ⊤ ∧ d ∣ U.den ∧
      ∀ i, ∃ a : A, a * (F i).coeff (k i) = U.den ∧
        ∀ j, a * (F i).coeff j ∈ U.num := by
  classical
  have hm (i : ι) : ∃ k, x.val.valuation ((F i).coeff k) ≠ 0 ∧
      ∀ j, x.val.valuation ((F i).coeff j) ≤ x.val.valuation ((F i).coeff k) := by
    let h := show (Set.range (F i).coeff).Finite from Finsupp.finite_range _
    obtain ⟨j, hj⟩ := hne i
    have hh (n : ℕ) : (F i).coeff n ∈ h.toFinset :=
      h.mem_toFinset.mpr (Set.mem_range_self n)
    obtain ⟨z, hz, hmax⟩ := h.toFinset.exists_max_image x.val.valuation ⟨_, hh j⟩
    obtain ⟨k, rfl⟩ := h.mem_toFinset.mp hz
    exact ⟨k, (lt_of_lt_of_le (pos_iff_ne_zero.mpr hj) (hmax _ (hh j))).ne',
      fun n ↦ hmax _ (hh n)⟩
  choose k hk hl using hm
  let m := fun i ↦ (F i).coeff (k i)
  let s := d * ∏ i, m i
  let a := fun i ↦ d * ∏ j ∈ Finset.univ.erase i, m j
  have he (i : ι) : a i * (F i).coeff (k i) = s := by
    unfold s a
    rw [mul_assoc, Finset.prod_erase_mul _ m (Finset.mem_univ i)]
  have hs : x.val.valuation s ≠ 0 := by
    unfold s
    rw [map_mul, map_prod]
    exact mul_ne_zero hd (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hk i)
  obtain ⟨π, hπ⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  have hc := (isContinuous_def _).mp ((mem_spa_iff _ _).mp x.property).1
  have ho : IsOpen {z | x.val.valuation z < x.val.valuation s} := Valuation.isContinuous_def.mp hc s
  obtain ⟨n, hn⟩ := Valuation.exists_pow_lt_of_isTopologicallyNilpotent
    (v := x.val.valuation) (γ := x.val.valuation s)
    (ho.mem_nhds (show x.val.valuation 0 < x.val.valuation s by
      rw [map_zero]; exact pos_iff_ne_zero.mpr hs)) hπ.isTopologicallyNilpotent
  let H := Set.finite_iUnion
    (fun i ↦ (show (Set.range (F i).coeff).Finite from Finsupp.finite_range _).image (a i * ·))
  let T := insert (π ^ n) H.toFinset
  have htop : Ideal.span (T : Set A) = ⊤ := Ideal.eq_top_of_isUnit_mem _
    (Ideal.subset_span (show π ^ n ∈ T from Finset.mem_insert_self _ _)) (hπ.isUnit.pow n)
  have hden := P.hasDenominatorPower_of_isOpen_span T s (Localization.Away s)
    (by rw [htop]; exact isOpen_univ)
  refine ⟨⟨T, s, hden⟩, k, ?_, htop, ⟨_, rfl⟩, fun i ↦ ⟨a i, he i, fun j ↦ ?_⟩⟩
  · refine (mem_rationalSubset_iff _ T s _).mpr ⟨x.property, ?_, ?_⟩
    · intro z hz
      apply (valuation_le_iff _ _ _).mp
      rcases Finset.mem_insert.mp hz with rfl | hz
      · rw [map_pow]; exact hn.le
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (H.mem_toFinset.mp hz)
      obtain ⟨_, ⟨j, rfl⟩, rfl⟩ := hi
      rw [← he i, map_mul _ (a i) _, map_mul _ (a i) _]
      exact mul_le_mul' le_rfl (hl i j)
    rw [← valuation_le_iff, map_zero, not_le]
    exact pos_iff_ne_zero.mpr hs
  exact Finset.mem_insert_of_mem (H.mem_toFinset.mpr
    (Set.mem_iUnion.mpr ⟨i, Set.mem_image_of_mem _ (Set.mem_range_self j)⟩))

omit [IsTopologicalRing A] [IsTateRing A] in
/-- Dividing the equation by the chosen coefficient preserves a simple
root and makes the coefficients power-bounded in every realization. -/
theorem normalize {B : Type*} [CommRing B] [TopologicalSpace B]
    (φ : A →+* B) {P : PairOfDefinition A} (U : P.Presentation)
    (hs : IsUnit (φ U.den))
    (hr : ∀ a ∈ U.num, IsPowerBounded (φ a * (↑hs.unit⁻¹ : B)))
    (G : A[X]) {k : ℕ} (hw : ∃ a : A, a * G.coeff k = U.den ∧
      ∀ j, a * G.coeff j ∈ U.num)
    (b : B) (he : (G.map φ).eval b = 0) (hd : IsUnit ((G.map φ).derivative.eval b)) :
    ∃ H : B[X], (∀ i, IsPowerBounded (H.coeff i)) ∧ H.coeff k = 1 ∧
      H.eval b = 0 ∧ IsUnit (H.derivative.eval b) := by
  obtain ⟨a, ha, ht⟩ := hw
  have hua : IsUnit (φ a) := isUnit_of_mul_isUnit_left (y := φ (G.coeff k))
    (by rw [← map_mul, ha]; exact hs)
  let u := φ a * (↑hs.unit⁻¹ : B)
  have eq (i : ℕ) : (C u * G.map φ).coeff i = φ (a * G.coeff i) * (↑hs.unit⁻¹ : B) := by
    rw [coeff_C_mul, coeff_map, map_mul, mul_right_comm]
  refine ⟨C u * G.map φ, fun i ↦ (eq i).symm ▸ hr _ (ht i), ?_, ?_, ?_⟩
  · rw [eq, ha, hs.mul_val_inv]
  · rw [eval_C_mul, he, mul_zero]
  rw [derivative_C_mul, eval_C_mul]
  exact (hua.mul (Units.isUnit _)).mul hd

end ScottishNine.Branch
end
