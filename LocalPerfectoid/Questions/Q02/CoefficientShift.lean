module

public import LocalPerfectoid.Questions.Q02.FiniteSeries

/-!
# Computing the two graph comparisons by shifting coefficients

The only lifting input concerns coefficients in a dense subring W of
the overlap. Each such coefficient has a representation φ(b) r^n at no
increase of norm, where r is the image of the Laurent variable.
No lift on either restricted-series ring is assumed.
-/

@[expose] public section
noncomputable section
namespace ScottishBook.Question02.Graph

open IsUltrametricDist TauCeti.Huber
variable {R T : Type*} [NormedCommRing R] [NormedCommRing T]

/-- The monomial shift, expressed entirely on coefficient rings. -/
structure Shift (φ : R →+* T) (t s : R) where
  W : Subring T
  r : T
  dense : Dense (W : Set T)
  maps : ∀ b, φ b ∈ W
  unit : IsUnit (φ s)
  fraction : φ s * r = φ t
  num : ‖φ t‖ ≤ 1
  den : ‖φ s‖ = 1
  shift : ∀ a ∈ W, ∃ (n : ℕ) (b : R), ‖b‖ ≤ ‖a‖ ∧ φ b * r ^ n = a

variable [IsUltrametricDist R] [IsUltrametricDist T] {φ : R →+* T} {t s : R}

theorem onSeries_indet (hc : Continuous φ) : onSeries hc (indet R) = indet T := by
  rw [indet, onSeries_comm, extend, weightedMap_weightedX]
  rfl

theorem term_mem (a : R) (j : ℕ) : const R a * indet R ^ j ∈ finiteSeries ⊤ := by
  refine ⟨fun n ↦ Subring.mem_top _, j + 1, fun n hn ↦ ?_⟩
  simp only [atTerm, Subring.coe_mul, SubmonoidClass.coe_pow, const_val, indet_val,
    MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X_pow,
    (Finsupp.single_injective (0 : Fin 1)).eq_iff]
  simp [show n ≠ j by omega]

variable [NormOneClass R]

theorem term_norm (a : R) (j : ℕ) : ‖const R a * indet R ^ j‖ ≤ ‖a‖ := by
  apply (norm_mul_le _ _).trans
  rw [norm_const]
  exact mul_le_of_le_one_right (norm_nonneg _) ((_root_.norm_pow_le _ _).trans
    (by rw [norm_indet, one_pow]))

namespace Shift
variable (H : Shift φ t s)

omit [IsUltrametricDist R] [NormOneClass R] in
private theorem variable_eq :
    let π := Ideal.Quotient.mk (Ideal.span {gauss T (relation (φ t) (φ s))})
    π (indet T) = π (const T H.r) := by
  let v := gauss T (relation (φ t) (φ s))
  let π := Ideal.Quotient.mk (Ideal.span {v})
  have hz : π v = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_singleton _))
  have h := (congrArg π (gauss_relation (φ t) (φ s))).symm.trans hz
  rw [map_sub, map_mul] at h
  apply ((H.unit.map (const T)).map π).mul_right_inj.mp
  change π (const T (φ s)) * π (indet T) = π (const T (φ s)) * π (const T H.r)
  rw [← sub_eq_zero.mp h, ← map_mul, ← map_mul, H.fraction]

/-- One finite series lifts by shifting each coefficient separately. -/
theorem lift_polynomial (hc : Continuous φ) (y : Series T) (hy : y ∈ finiteSeries H.W) :
    ∃ x ∈ finiteSeries (⊤ : Subring R), ‖x‖ ≤ ‖y‖ ∧
      gauss T (relation (φ t) (φ s)) ∣ onSeries hc x - y := by
  let v := gauss T (relation (φ t) (φ s))
  let π := Ideal.Quotient.mk (Ideal.span {v})
  choose n b hb he using fun j ↦ H.shift _ (hy.1 j)
  let x (j : ℕ) := const R (b j) * indet R ^ (n j + j)
  have hterm (j : ℕ) : π (onSeries hc (x j)) =
      π (const T (atTerm y j) * indet T ^ j) := by
    dsimp only [x]
    have hr : π (indet T) = π (const T H.r) := H.variable_eq
    rw [map_mul, onSeries_const, map_pow, onSeries_indet, map_mul, map_pow, hr,
      pow_add, ← mul_assoc, ← map_pow, ← map_mul, ← map_pow, ← map_mul, he,
      map_mul, map_pow, hr]
  obtain ⟨N, hN⟩ := finite_expansion hy
  refine ⟨∑ j ∈ Finset.range N, x j, AddSubgroup.sum_mem _ (fun j _ ↦ term_mem _ _), ?_, ?_⟩
  · exact norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun j _ ↦
      (term_norm _ _).trans ((hb j).trans (term_bound y j))
  · apply Ideal.mem_span_singleton.mp
    apply Ideal.Quotient.eq.mp
    change π (onSeries hc _) = π y
    rw [map_sum, map_sum, Finset.sum_congr rfl (fun j _ ↦ hterm j), ← map_sum, ← hN]

/-- All dense-series hypotheses of the comparison theorem follow from
a coefficient shift, injectivity, and a Laurent relation. -/
theorem reduction [NormMulClass T] (hc : Continuous φ) (hi : Function.Injective φ)
    (h : t = 1 ∨ s = 1) :
    Reduction (onSeries hc) (gauss R (relation t s)) (gauss T (relation (φ t) (φ s)))
      (finiteSeries ⊤) (finiteSeries H.W) := by
  refine ⟨dense_finiteSeries (by simp), dense_finiteSeries H.dense, ?_, ?_,
    H.lift_polynomial hc, ?_⟩
  · rintro x ⟨-, N, hN⟩
    refine ⟨fun n ↦ ?_, N, fun n hn ↦ ?_⟩
    · rw [term_map]; exact H.maps _
    · rw [term_map, hN n hn, map_zero]
  · rintro y ⟨hy, N, hN⟩
    refine ⟨?_, N + 1, ?_⟩
    · intro n
      cases n with
      | zero =>
        rw [term_graph_zero]
        exact H.W.mul_mem (H.maps t) (hy _)
      | succ n =>
        rw [term_graph_succ]
        exact H.W.sub_mem (H.W.mul_mem (H.maps t) (hy _)) (H.W.mul_mem (H.maps s) (hy _))
    · rintro (_ | n) hn
      · omega
      · rw [term_graph_succ, hN _ (by omega), hN n (by omega), mul_zero, mul_zero, sub_self]
  · exact fun x hx ↦ polynomial_cancel hc hi h H.num H.den (finite_polynomial hx)

end Shift

variable {A B C D : Type} [NormedCommRing A] [NormedCommRing B]
  [NormedCommRing C] [NormedCommRing D] [IsUltrametricDist A]
  [IsUltrametricDist B] [IsUltrametricDist C] [IsUltrametricDist D]
  [CompleteSpace B] [CompleteSpace C] [CompleteSpace D] [NormMulClass D] [NormOneClass D]
  {S : Square A B C D} (H : S.Strict)

omit [CompleteSpace B] in
theorem Square.Strict.annulus_of_shift [NormOneClass C]
    (hC : IsPowMul (norm : C → ℝ)) (hg : ∀ x, ‖S.g x‖ ≤ ‖x‖)
    (hi : Function.Injective S.g) (u : A) (shift : Shift S.g (S.r u) 1) :
    H.annulusTest u := by
  have hD : IsPowMul (norm : D → ℝ) := fun x _ _ ↦ norm_pow x _
  have hred := shift.reduction H.cg hi (Or.inr rfl)
  rw [map_one] at hred
  exact H.annulus_of_reduction hC hD hg u hred

omit [CompleteSpace C] in
theorem Square.Strict.disc_of_shift [NormOneClass B]
    (hB : IsPowMul (norm : B → ℝ)) (hf : ∀ x, ‖S.f x‖ ≤ ‖x‖)
    (hi : Function.Injective S.f) (u : A) (shift : Shift S.f 1 (S.l u)) :
    H.discTest u := by
  have hD : IsPowMul (norm : D → ℝ) := fun x _ _ ↦ norm_pow x _
  have hred := shift.reduction H.cf hi (Or.inl rfl)
  rw [map_one] at hred
  exact H.disc_of_reduction hB hD hf u hred

end ScottishBook.Question02.Graph
end
end
