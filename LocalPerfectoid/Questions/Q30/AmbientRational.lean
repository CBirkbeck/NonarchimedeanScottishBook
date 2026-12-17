module
import TauCeti.RingTheory.AdicCompletion.Noetherian
public import LocalPerfectoid.Questions.Q30.AmbientBound
/-! # Dimension upper bound on the product of a rational annulus with a disc -/
@[expose] public section
noncomputable section
namespace ScottishThirty.AmbientBound
open Disc Annulus TauCeti TauCeti.Huber Filter Topology

variable {A : Type} [NormedCommRing A] [IsUltrametricDist A]

theorem entry_pow_X (i j : ℕ) : entry i ((X : Series A) ^ j) = if i = j then 1 else 0 := by
  induction j generalizing i with
  | zero => rw [pow_zero, ← map_one C, entry_C]
  | succ j ih =>
    rw [pow_succ]
    cases i <;> simp [ih]

theorem poly_surj (U : Subring A) (V : Subring (Series A))
    (hu : ∀ x, x ∈ U ↔ ‖x‖ ≤ 1) (hv : ∀ x, x ∈ V ↔ ‖x‖ ≤ 1)
    (J : Ideal V) (hj : IsOpen (J : Set V))
    (f : U →+* V) (hf : ∀ x, (f x).val = C x.val)
    (v : V) (hv' : v.val = X) {D : Type} [CommRing D] (p : D →+* (↥V ⧸ J))
    (h : ∀ x, Ideal.Quotient.mk J (f x) ∈ p.range)
    (h' : Ideal.Quotient.mk J v ∈ p.range) : Function.Surjective p := by
  intro z
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  let a (i : ℕ) : U := ⟨entry i x.val, (hu _).mpr
    ((entry_bound i x.val).trans ((hv _).mp x.property))⟩
  obtain ⟨ε, hε, he⟩ := Metric.isOpen_iff.mp hj 0 J.zero_mem
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp (entry_null x.val) ε hε)
  let y := ∑ i ∈ Finset.range N, f (a i) * v ^ i
  have hy (i : ℕ) : entry i y.val = if i < N then entry i x.val else 0 := by
    change entry i (V.subtype _) = _
    rw [map_sum, map_sum]
    simp only [map_mul, map_pow, Subring.subtype_apply, hf, hv', entry_C_mul, entry_pow_X,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range, a]
  have he' : x - y ∈ J := by
    apply he
    rw [Metric.mem_ball, dist_zero_right]
    change ‖x.val - y.val‖ < ε
    obtain ⟨i, hi⟩ := exists_entry_norm (x.val - y.val)
    rw [← hi, map_sub, hy]
    split
    · rwa [sub_self, norm_zero]
    · rename_i hn
      simpa using hN i (le_of_not_gt hn)
  rw [Ideal.Quotient.eq.mpr he']
  change Ideal.Quotient.mk J y ∈ p.range
  unfold y
  rw [map_sum]
  apply Subring.sum_mem
  intro i _
  rw [map_mul, map_pow]
  exact p.range.mul_mem (h _) (p.range.pow_mem h' _)

theorem special_bound [NormOneClass A] (U : Subring A) [IsNoetherianRing U]
    (V : Subring (Series A))
    (hu : ∀ x, x ∈ U ↔ ‖x‖ ≤ 1) (hv : ∀ x, x ∈ V ↔ ‖x‖ ≤ 1)
    (u : U) (t : V) (ht : t.val = C u.val)
    (hj : IsOpen (Ideal.span {t} : Set V))
    (hd : ringKrullDim (↥U ⧸ Ideal.span {u}) ≤ 1) :
    IsNoetherianRing (↥V ⧸ Ideal.span {t}) ∧ ringKrullDim (↥V ⧸ Ideal.span {t}) ≤ 2 := by
  let f := (C.comp U.subtype).codRestrict V fun x ↦
    (hv _).mpr ((norm_C x.val).trans_le ((hu _).mp x.property))
  let v : V := ⟨X, (hv _).mpr (by simp)⟩
  let q := Ideal.Quotient.mk (Ideal.span {t})
  let p := Patching.principalMap f u
  have ht' : f u = t := Subtype.ext ht.symm
  subst t
  let g := Polynomial.eval₂RingHom p (q v)
  have hs : Function.Surjective g := by
    apply poly_surj U V hu hv _ hj f (fun _ ↦ rfl) v rfl
    · intro x
      exact ⟨Polynomial.C (Ideal.Quotient.mk _ x), Polynomial.eval₂_C _ _⟩
    exact ⟨Polynomial.X, Polynomial.eval₂_X _ _⟩
  refine ⟨isNoetherianRing_of_surjective _ _ g hs, (ringKrullDim_le_of_surjective g hs).trans ?_⟩
  rw [Polynomial.ringKrullDim_of_isNoetherianRing]
  exact (add_le_add_left hd _).trans (by norm_num)

theorem generic_two {U B : Type} [CommRing U] [IsDomain U] [IsNoetherianRing U]
    [CommRing B] [Algebra U B] (π : U) [IsLocalization.Away π B]
    (hne : π ≠ 0) (hj : π ∈ Ring.jacobson U)
    (hd : ringKrullDim (U ⧸ Ideal.span {π}) ≤ 2) :
    ringKrullDim B ≤ 2 := by
  have hdim : ringKrullDim U ≤ 2 + 1 := by
    rw [← ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_jacobson
      (IsSMulRegular.of_ne_zero hne) hj]
    exact add_le_add_left hd _
  rw [ringKrullDim_le_iff_isMaximal_height_le]
  intro P hp
  obtain ⟨M, hm, hM⟩ := (P.under U).exists_le_maximal (Ideal.IsPrime.ne_top')
  have hlt : P.under U < M := hM.lt_of_ne fun he ↦ by
    have ht : π ∈ P.under U := he.symm ▸ Ring.jacobson_le_of_isMaximal M hj
    exact hp.ne_top (P.eq_top_of_isUnit_mem ht (IsLocalization.Away.algebraMap_isUnit π))
  have hs := Ideal.height_add_one_le_of_lt_of_isPrime hlt
  rw [IsLocalization.height_under (Submonoid.powers π)] at hs
  have hm' : M.height ≤ 2 + 1 := by
    apply WithBot.coe_le_coe.mp
    simpa using (Ideal.height_le_ringKrullDim_of_ne_top hm.ne_top).trans hdim
  have hP : P.height ≤ 2 := (ENat.add_le_add_iff_right (by simp)).mp (hs.trans hm')
  simpa using WithBot.coe_le_coe.mpr hP

theorem rational_dimension (k : Type) [Field k] (l r : ℚ) (hl : l ≤ r) :
    ringKrullDim (Series (R k (l : ℝ) (r : ℝ))) ≤ 2 := by
  let B := R k (l : ℝ) (r : ℝ)
  have := tate_ordinary k l r
  have := ordinary_domain k (Rat.cast_le.mpr hl)
  have := noetherian_integral_ordinary k l r hl
  let U := powerBoundedSubring B
  have hp := pseudo_pi k l r
  have hpm := norm_pow_mul k (Rat.cast_le.mpr hl)
  have hu (x : B) : x ∈ U ↔ ‖x‖ ≤ 1 :=
    mem_powerBoundedSubring.trans (hp.isPowerBounded_iff_norm_le_one hpm)
  let u : U := ⟨term (1, 0) 1, (hu _).mpr (pi_small _ _ _).le⟩
  have H : IsPseudoUniformizer (C u.val) := IsPseudoUniformizer.of_norm_lt_one
    (hp.isUnit.map C) ((norm_C _).trans_lt (pi_small _ _ _))
  have : IsTateRing (Series B) :=
    IsTateRing.of_isUnit_norm_lt_one H.isUnit ((norm_C _).trans_lt (pi_small _ _ _))
  let V := powerBoundedSubring (Series B)
  have hv (x : Series B) : x ∈ V ↔ ‖x‖ ≤ 1 :=
    mem_powerBoundedSubring.trans (H.isPowerBounded_iff_norm_le_one (Disc.isPowMul hpm))
  let v : V := ⟨C u.val, (hv _).mpr ((norm_C _).trans_le ((hu _).mp u.property))⟩
  have ho : IsOpen (U : Set B) := isOpen_powerBoundedSubring _
  have ho' : IsOpen (V : Set (Series B)) := isOpen_powerBoundedSubring _
  have hb : IsBounded (U : Set B) := (isBounded_closedBall_zero 1).subset
    fun x hx ↦ mem_closedBall_zero_iff.mpr ((hu x).mp hx)
  have hb' : IsBounded (V : Set (Series B)) := (isBounded_closedBall_zero 1).subset
    fun x hx ↦ mem_closedBall_zero_iff.mpr ((hv x).mp hx)
  have hi := U.isAdic_span_singleton_of_isOpen_of_isBounded ho hb hp u.property
  have hi' := V.isAdic_span_singleton_of_isOpen_of_isBounded ho' hb' H v.property
  have hj : IsOpen (Ideal.span {u} : Set U) := by
    simpa only [pow_one] using (isAdic_iff.mp hi).1 1
  have hj' : IsOpen (Ideal.span {v} : Set V) := by
    simpa only [pow_one] using (isAdic_iff.mp hi').1 1
  obtain ⟨hN, hd⟩ := special_bound U V hu hv u v rfl hj'
    (Dimension.special k l r hl U ho hu u rfl hj)
  have := V.isAdicComplete_span_singleton ho' hb' v H
  have := V.isLocalizationAway_of_isOpen ho' v H.isTopologicallyNilpotent H.isUnit
  have := Ideal.isNoetherianRing_of_isAdicComplete _ (Submodule.fg_span_singleton v)
  exact generic_two v (fun h ↦ H.isUnit.ne_zero (congrArg Subtype.val h))
    (IsAdicComplete.le_jacobson (Ideal.span {v}) (Ideal.subset_span (Set.mem_singleton _))) hd

end ScottishThirty.AmbientBound
end
