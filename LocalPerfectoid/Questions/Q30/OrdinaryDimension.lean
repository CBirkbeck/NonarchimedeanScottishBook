module

public import LocalPerfectoid.Questions.Q30.OrdNoeth
public import Mathlib.RingTheory.KrullDimension.Regular
public import Mathlib.RingTheory.KrullDimension.PID
public import Mathlib.RingTheory.Ideal.GoingUp

/-!
# Dimension of the ordinary rational annulus

Choose a common denominator m of the endpoints. In the special fibre,
the two endpoint shifts U and V of degree ±m have product zero for a
nondegenerate interval and product one at a singleton. The fibre is
integral over the image of the polynomial algebra sending X to U+V.
Its dimension bound passes to the generic fibre by the principal ideal
theorem and the fact that π belongs to the Jacobson radical.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty.Annulus
open TauCeti TauCeti.Huber IntegralGenerators Polynomial

namespace Dimension

/-- Inverting a regular element of the Jacobson radical loses at least
one dimension. Here only the case of special fibre dimension at most one
is needed. -/
theorem generic {U B : Type} [CommRing U] [IsDomain U] [IsNoetherianRing U]
    [CommRing B] [Algebra U B] (π : U) [IsLocalization.Away π B]
    (hne : π ≠ 0) (hj : π ∈ Ring.jacobson U)
    (hd : ringKrullDim (U ⧸ Ideal.span {π}) ≤ 1) :
    Ring.KrullDimLE 1 B := by
  have hdim : ringKrullDim U ≤ 2 := by
    rw [← ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_jacobson
      (IsSMulRegular.of_ne_zero hne) hj]
    exact (add_le_add_left hd _).trans (by norm_num)
  rw [Ring.krullDimLE_iff, Nat.cast_one, ringKrullDim_le_iff_isMaximal_height_le]
  intro P hp
  obtain ⟨M, hm, hM⟩ := (P.under U).exists_le_maximal (Ideal.IsPrime.ne_top')
  have hlt : P.under U < M := hM.lt_of_ne fun he ↦ by
    have ht : π ∈ P.under U := he.symm ▸ Ring.jacobson_le_of_isMaximal M hj
    exact hp.ne_top (P.eq_top_of_isUnit_mem ht (IsLocalization.Away.algebraMap_isUnit π))
  have hs := Ideal.height_add_one_le_of_lt_of_isPrime hlt
  rw [IsLocalization.height_under (Submonoid.powers π)] at hs
  have hm' : M.height ≤ 1 + 1 := by
    apply WithBot.coe_le_coe.mp
    rw [WithBot.coe_add, WithBot.coe_one, one_add_one_eq_two]
    exact (Ideal.height_le_ringKrullDim_of_ne_top hm.ne_top).trans hdim
  have hP : P.height ≤ 1 := (ENat.add_le_add_iff_right (by simp)).mp (hs.trans hm')
  exact_mod_cast hP

theorem integral_dim (k : Type) [Field k] (Q : Type) [CommRing Q]
    [Algebra k[X] Q] [Algebra.IsIntegral k[X] Q] : ringKrullDim Q ≤ 1 := by
  have hh : StrictMono (PrimeSpectrum.comap (algebraMap k[X] Q)) := fun P Q h ↦ by
    rw [← PrimeSpectrum.asIdeal_lt_asIdeal, PrimeSpectrum.comap_asIdeal,
      PrimeSpectrum.comap_asIdeal]
    exact Ideal.IsIntegral.under_lt_under ((PrimeSpectrum.asIdeal_lt_asIdeal P Q).2 h)
  have hdim : Ring.KrullDimLE 1 k[X] := inferInstance
  exact (Order.krullDim_le_of_strictMono _ hh).trans
    (by change ringKrullDim k[X] ≤ 1; simpa using Ring.krullDimLE_iff.mp hdim)

/-- U and V are integral over the parameter X = U+V if their product
comes from the base. The same quadratic handles both UV = 0 and UV = 1. -/
theorem endpoint_integral {D Q : Type} [CommRing D] [IsDomain D] [CommRing Q] [Algebra D Q]
    (u v : Q) (x y : D) (hx : algebraMap D Q x = u + v) (h : u * v = algebraMap D Q y) :
    IsIntegral D u := by
  refine ⟨X * (X - C x) + C y, (monic_X.mul (monic_X_sub_C x)).add_of_left ?_, ?_⟩
  · rw [degree_mul, degree_X, degree_X_sub_C]
    exact degree_C_le.trans_lt (by norm_num)
  rw [eval₂_add, eval₂_mul, eval₂_sub, eval₂_X, eval₂_C, eval₂_C, hx,
    sub_add_cancel_left, mul_neg, h, neg_add_cancel]

/-- To prove integrality on the special fibre, it suffices to check the
generators of any dense subring of the ball. -/
theorem integral_dense {A D : Type} [NormedCommRing A] [CommRing D]
    (U : Subring A) (J : Ideal U) (ho : IsOpen (U : Set A)) (hj : IsOpen (J : Set U))
    [Algebra D (↥U ⧸ J)]
    (hd : ∀ S : Subring A,
      (∀ y : U, IsIntegral D (Ideal.Quotient.mk J y) → y.val ∈ S) →
      ∀ x : U, x.val ∈ closure (S : Set A)) :
    Algebra.IsIntegral D (↥U ⧸ J) := by
  let T := (integralClosure D (↥U ⧸ J)).toSubring.comap (Ideal.Quotient.mk J)
  let S := T.map U.subtype
  let E := Subtype.val '' (J : Set U)
  have he : IsOpen E := ho.isOpenMap_subtypeVal _ hj
  have h0 : (0 : A) ∈ E := ⟨0, J.zero_mem, rfl⟩
  constructor
  intro z
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  have hx := hd S (fun y hy ↦ ⟨y, hy, rfl⟩) x
  obtain ⟨y, hy, hys⟩ := mem_closure_iff.mp hx ((fun a ↦ x.val - a) ⁻¹' E)
    (he.preimage (by fun_prop)) (show x.val - x.val ∈ E by rwa [sub_self])
  obtain ⟨w, hw, rfl⟩ := Subring.mem_map.mp hys
  obtain ⟨j, hj, hj'⟩ := hy
  have h' : x - w ∈ J := (show j = x - w from Subtype.ext hj') ▸ hj
  rw [Ideal.Quotient.eq.mpr h']
  exact hw

theorem term_pow (l r : ℝ) (k : Type) [Field k] (z : Exp) (n : ℕ) :
    (term z 1 : R k l r) ^ n = term (n • z) 1 := by
  induction n with
  | zero =>
    rw [pow_zero, zero_smul]
    exact (UniformSpace.Completion.coe_one (Poly k l r)).symm
  | succ n ih => rw [pow_succ, ih, term_mul, one_mul, succ_nsmul]

/-- Clear both endpoint denominators at once. -/
theorem scales (l r : ℚ) :
    ∃ (m : ℕ) (t h : ℤ), 0 < m ∧ (l : ℝ) * m = t ∧ (r : ℝ) * m = h := by
  refine ⟨l.den * r.den, l.num * r.den, r.num * l.den, Nat.mul_pos l.den_pos r.den_pos, ?_, ?_⟩
  · push_cast
    rw [← mul_assoc, scaled]
  push_cast
  rw [mul_comm (l.den : ℝ), ← mul_assoc, scaled]

section Monomials
variable {l r : ℝ} {m : ℕ} {t h : ℤ}

theorem shift_bounds (hlr : l ≤ r) (ht : l * m = t) (hh : r * m = h) :
    t ≤ h ∧ W l r (h, (m : ℤ)) ≤ 1 ∧ W l r (-t, -(m : ℤ)) ≤ 1 := by
  have e := mul_le_mul_of_nonneg_right hlr (Nat.cast_nonneg (α := ℝ) m)
  have he : (t : ℝ) ≤ h := by rwa [ht, hh] at e
  refine ⟨by exact_mod_cast he, ?_, ?_⟩
  · simp only [integral_iff, Int.cast_natCast, ht, hh]
    exact ⟨he, le_rfl⟩
  simp only [integral_iff, Int.cast_neg, Int.cast_natCast, mul_neg, ht, hh]
  exact ⟨le_rfl, neg_le_neg he⟩

/-- Every integral monomial raised to the m-th power is a product of
nonnegative powers of π and one of the two boundary shifts. -/
theorem split_power (ht : l * m = t) (hh : r * m = h) (z : Exp) (hz : W l r z ≤ 1) :
    ∃ (e n : ℕ) (w : Exp), (w = (h, (m : ℤ)) ∨ w = (-t, -(m : ℤ))) ∧
      m • z = e • ((1, 0) : Exp) + n • w := by
  obtain ⟨d, j⟩ := z
  obtain ⟨hl, hr⟩ := integral_iff.mp hz
  change l * j ≤ d at hl
  change r * j ≤ d at hr
  rcases le_total 0 j with hj | hj
  · have hc : h * j ≤ (m : ℤ) * d := by
      have h' : (h : ℝ) * j ≤ (m : ℝ) * d := by
        rw [← hh, mul_comm r, mul_assoc]
        exact mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _)
      exact_mod_cast h'
    refine ⟨((m : ℤ) * d - h * j).toNat, j.toNat, (h, (m : ℤ)), Or.inl rfl, ?_⟩
    simp only [Prod.smul_mk, Prod.mk_add_mk, Prod.mk.injEq, nsmul_eq_mul,
      Int.toNat_of_nonneg (sub_nonneg.mpr hc), Int.toNat_of_nonneg hj]
    constructor <;> ring
  have hc : t * j ≤ (m : ℤ) * d := by
    have h' : (t : ℝ) * j ≤ (m : ℝ) * d := by
      rw [← ht, mul_comm l, mul_assoc]
      exact mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)
    exact_mod_cast h'
  refine ⟨((m : ℤ) * d - t * j).toNat, (-j).toNat, (-t, -(m : ℤ)), Or.inr rfl, ?_⟩
  simp only [Prod.smul_mk, Prod.mk_add_mk, Prod.mk.injEq, nsmul_eq_mul,
    Int.toNat_of_nonneg (sub_nonneg.mpr hc), Int.toNat_of_nonneg (neg_nonneg.mpr hj)]
  constructor <;> ring

variable {k : Type} [Field k] {U : Subring (R k l r)}

/-- The product of the two shifts is a nonnegative power of π. -/
theorem shift_product (π u v : U) (hπ : π.val = term (1, 0) 1)
    (hu : u.val = term (h, (m : ℤ)) 1) (hv : v.val = term (-t, -(m : ℤ)) 1)
    (he : t ≤ h) : u * v = π ^ (h - t).toNat := by
  apply Subtype.ext
  rw [Subring.coe_mul, Subring.coe_pow, hπ, hu, hv, term_mul, term_pow, one_mul]
  simp [Prod.smul_mk, ← sub_eq_add_neg, max_eq_left (sub_nonneg.mpr he)]

theorem integral_term {D Q : Type} [CommRing D] [CommRing Q] [Algebra D Q]
    (f : U →+* Q) (π u v : U) (hπ : π.val = term (1, 0) 1)
    (hu : u.val = term (h, (m : ℤ)) 1) (hv : v.val = term (-t, -(m : ℤ)) 1)
    (hp : f π = 0) (hi : IsIntegral D (f u)) (hj : IsIntegral D (f v))
    (hm : 0 < m) (ht : l * m = t) (hh : r * m = h)
    (z : Exp) (hz : W l r z ≤ 1) (x : U) (hx : x.val = term z 1) :
    IsIntegral D (f x) := by
  obtain ⟨e, n, w, hw, he⟩ := split_power ht hh z hz
  obtain ⟨y, hy, hy'⟩ : ∃ y : U, y.val = term w 1 ∧ IsIntegral D (f y) := by
    rcases hw with rfl | rfl
    · exact ⟨u, hu, hi⟩
    exact ⟨v, hv, hj⟩
  have hpow : x ^ m = π ^ e * y ^ n := by
    apply Subtype.ext
    rw [Subring.coe_mul, Subring.coe_pow, Subring.coe_pow, Subring.coe_pow, hx, hπ, hy,
      term_pow, term_pow, term_pow, term_mul, one_mul, he]
  apply IsIntegral.of_pow hm
  rw [← map_pow, hpow, map_mul, map_pow, map_pow, hp]
  exact (isIntegral_zero.pow _).mul (hy'.pow _)

end Monomials

/-- The sum of the two boundary shifts gives a single polynomial parameter
on the special fibre. -/
theorem special (k : Type) [Field k] (l r : ℚ) (hlr : l ≤ r)
    (U : Subring (R k l r)) (ho : IsOpen (U : Set (R k l r)))
    (hu : ∀ x, x ∈ U ↔ ‖x‖ ≤ 1) (π : U) (hπ : π.val = term (1, 0) 1)
    (hj : IsOpen (Ideal.span {π} : Set U)) : ringKrullDim (↥U ⧸ Ideal.span {π}) ≤ 1 := by
  obtain ⟨m, t, h, hm, ht, hh⟩ := scales l r
  obtain ⟨he, hw, hw'⟩ := shift_bounds (Rat.cast_le.mpr hlr) ht hh
  let b (z : Exp) (hz : W l r z ≤ 1) : U := ⟨term z 1, (hu _).mpr
    ((norm_term _ one_ne_zero).trans_le hz)⟩
  let u := b _ hw
  let v := b _ hw'
  let J := Ideal.span {π}
  let Q := ↥U ⧸ J
  let f : U →+* Q := Ideal.Quotient.mk J
  let ck : k →+* U := (c _ _).codRestrict U fun x ↦ (hu _).mpr (constant_le k l r x)
  let := (eval₂RingHom (f.comp ck) (f u + f v)).toAlgebra
  have hx : algebraMap k[X] Q X = f u + f v := eval₂_X _ _
  have hp : f π = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_singleton _))
  let y := (0 : k[X]) ^ (h - t).toNat
  have hmul : f u * f v = algebraMap k[X] Q y := by
    unfold y
    rw [← map_mul, shift_product (m := m) π u v hπ rfl rfl he, map_pow, map_pow, hp, map_zero]
  have hi := endpoint_integral (f u) (f v) X y hx hmul
  have hi' := endpoint_integral (f v) (f u) X y (hx.trans (add_comm ..))
    ((mul_comm ..).trans hmul)
  have : Algebra.IsIntegral k[X] Q := by
    apply integral_dense U J ho hj
    intro S hS x
    apply dense_ball k l r S _ _ x.val ((hu _).mp x.property)
    · rintro _ ⟨z, hz, rfl⟩
      have ht' := weight_le hlr hz
      exact hS (b z ht') (integral_term f π u v hπ rfl rfl hp hi hi' hm ht hh z ht' _ rfl)
    intro a
    have ha : f (ck a) = algebraMap k[X] Q (C a) :=
      (eval₂_C (a := a) (f.comp ck) (f u + f v)).symm
    exact hS (ck a) (show IsIntegral k[X] (f (ck a)) by rw [ha]; exact isIntegral_algebraMap)
  exact integral_dim k Q

end Dimension

theorem ordinary_domain (k : Type) [Field k] {l r : ℝ} (hlr : l ≤ r) :
    IsDomain (R k l r) := by
  let v := gaussNorm (k := k) le_rfl hlr
  have : Nontrivial (R k l r) := NormOneClass.nontrivial
  have : NoZeroDivisors (R k l r) := by
    constructor
    intro x y he
    have h' := congrArg v he
    rw [map_mul, map_zero, mul_eq_zero] at h'
    exact h'.imp (v.eq_zero_of_map_eq_zero' _) (v.eq_zero_of_map_eq_zero' _)
  exact NoZeroDivisors.to_isDomain _

/-- Ordinary Laurent annuli with rational endpoints have
Krull dimension at most one. -/
theorem ordinary_dimension (k : Type) [Field k] (l r : ℚ) (hlr : l ≤ r) :
    Ring.KrullDimLE 1 (R k (l : ℝ) (r : ℝ)) := by
  have := tate_ordinary k l r
  have := noetherian_integral_ordinary k l r hlr
  have hπ := pseudo_pi k l r
  let U := powerBoundedSubring (R k l r)
  have hpm := norm_pow_mul k (Rat.cast_le.mpr hlr)
  have hu (x : R k l r) : x ∈ U ↔ ‖x‖ ≤ 1 :=
    mem_powerBoundedSubring.trans (hπ.isPowerBounded_iff_norm_le_one hpm)
  have hb : IsBounded (U : Set (R k l r)) := by
    rw [show (U : Set (R k l r)) = _ from hπ.coe_powerBoundedSubring_eq_closedBall hpm]
    exact isBounded_closedBall_zero 1
  have ho : IsOpen (U : Set (R k l r)) := isOpen_powerBoundedSubring _
  let π : U := ⟨term (1, 0) 1, (hu _).mpr (pi_small _ _ _).le⟩
  have hi := U.isAdic_span_singleton_of_isOpen_of_isBounded ho hb hπ π.property
  have hj : IsOpen (Ideal.span {π} : Set U) := by
    simpa only [pow_one] using (isAdic_iff.mp hi).1 1
  have := U.isAdicComplete_span_singleton ho hb π hπ
  have := U.isLocalizationAway_of_isOpen ho π hπ.isTopologicallyNilpotent hπ.isUnit
  have := ordinary_domain k (Rat.cast_le.mpr hlr)
  have hn : π ≠ 0 := fun h ↦ hπ.isUnit.ne_zero (congrArg Subtype.val h)
  exact Dimension.generic π hn
    (IsAdicComplete.le_jacobson (Ideal.span {π}) (Ideal.subset_span (Set.mem_singleton _)))
    (Dimension.special k l r hlr U ho hu π rfl hj)

end ScottishThirty.Annulus
end
