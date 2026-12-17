module

public import LocalPerfectoid.Questions.Q39.Criterion
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.RationalSubset.Basic
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Center
public import Mathlib.RingTheory.Valuation.ExtendToLocalization
public import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import TauCeti.AlgebraicGeometry.AdicSpace.ValuationSpectrum.Center
import TauCeti.RingTheory.Valuation.Continuous.Horizontal
import TauCeti.RingTheory.Valuation.Continuous.TopologicallyNilpotent
import TauCeti.Topology.Algebra.Ring.Subring

/-! # Centers on algebraic blowup charts

On the adic domain where a generator has maximal nonzero value, the center
is a continuous map onto the special fibre of the affine blowup chart.
The pointwise construction works for arbitrary rank. Horizontal restriction
preserves comparison against any divisor of a power of the pseudouniformizer.
The chart domains recover all rational opens, and their centers commute with
the Čech face maps and product refinements. -/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts
open TauCeti.Huber TauCeti.ValuationSpectrum Topology IsLocalization
variable {B : Type*} [CommRing B] [TopologicalSpace B] {R : Subring B}
variable {I : Ideal R} {d : R}

namespace Center

abbrev Ring (I : Ideal R) (d : R) := I.affineBlowup d (Localization.Away d)

/-- Locus of a generator of the ideal of maximal nonzero value. -/
def domain (I : Ideal R) (d : R) : Set (spa R) :=
  {x | x.val.valuation d ≠ 0 ∧ ∀ a ∈ I, x.val.valuation a ≤ x.val.valuation d}

private theorem power_bound (x : domain I d) (n : ℕ) {a : R} (ha : a ∈ I ^ n) :
    x.val.val.valuation a ≤ x.val.val.valuation d ^ n := by
  induction n generalizing a with
  | zero => rw [pow_zero]; exact valuation_le_one_of_mem_spa x.val.property a.property
  | succ n ih =>
    rw [pow_succ] at ha ⊢
    refine Submodule.mul_induction_on ha (fun b hb c hc ↦ ?_) (fun b c hb hc ↦ ?_)
    · rw [Subring.coe_mul, map_mul]
      exact mul_le_mul' (ih hb) (x.property.2 c hc)
    rw [Subring.coe_add]
    exact x.val.val.valuation.map_add_le hb hc

/-- The valuation on the ambient localization of the blowup chart. -/
def value (x : domain I d) : Valuation (Localization.Away d)
    (@ValuativeRel.ValueGroupWithZero B _ x.val.val.toValuativeRel) :=
  (x.val.val.valuation.comap R.subtype).extendToLocalization (S := Submonoid.powers d)
    (Submonoid.powers_le.mpr x.property.1) _

theorem value_base (x : domain I d) (a : R) :
    value x (algebraMap R (Localization.Away d) a) = x.val.val.valuation a :=
  Valuation.extendToLocalization_apply_map_apply ..

theorem value_eq (x : domain I d) {n : ℕ} {a : R} {z : Localization.Away d}
    (e : (algebraMap R _ d) ^ n * z = algebraMap R _ a) :
    x.val.val.valuation d ^ n * value x z = x.val.val.valuation a := by
  simpa only [map_mul, map_pow, value_base] using congrArg (value x) e

theorem value_le_one (hd : d ∈ I) (x : domain I d) (a : Ring I d) : value x a ≤ 1 := by
  obtain ⟨n, y, hy, e⟩ := (Ideal.mem_affineBlowup_iff hd).mp a.property
  apply (mul_le_mul_iff_right₀ (pow_pos (pos_iff_ne_zero.mpr x.property.1) n)).mp
  rw [value_eq x e, mul_one]
  exact power_bound x n hy

/-- The center in the prime spectrum of the actual affine chart. -/
def point (hd : d ∈ I) (x : domain I d) : PrimeSpectrum (Ring I d) where
  asIdeal :=
    { carrier := {a | value x a < 1}
      zero_mem' := by change value x 0 < 1; simp
      add_mem' := fun {a b} ha hb ↦ (value x).map_add_lt (x := a.val) (y := b.val) ha hb
      smul_mem' := by
        intro a b hb
        change value x (a.val * b.val) < 1
        rw [map_mul]
        exact lt_of_le_of_lt (mul_le_mul' (value_le_one hd x a) le_rfl)
          (by rw [one_mul]; exact hb) }
  isPrime := by
    constructor
    · rw [Ideal.ne_top_iff_one]
      change ¬ value x 1 < 1
      simp
    intro a b hab
    change value x (a.val * b.val) < 1 at hab
    change value x a < 1 ∨ value x b < 1
    rw [map_mul] at hab
    by_contra! h
    exact hab.not_ge (one_le_mul_of_one_le_of_one_le h.1 h.2)

theorem mem_point (hd : d ∈ I) (x : domain I d) (z : Ring I d) :
    z ∈ (point hd x).asIdeal ↔ value x z < 1 := Iff.rfl

theorem mem_point_iff (hd : d ∈ I) (x : domain I d) (z : Ring I d)
    {n : ℕ} {a : R} (e : (algebraMap R _ d) ^ n * z.val = algebraMap R _ a) :
    z ∈ (point hd x).asIdeal ↔ x.val.val.valuation a < x.val.val.valuation d ^ n := by
  rw [mem_point, ← mul_lt_mul_iff_right₀ (pow_pos (pos_iff_ne_zero.mpr x.property.1) n),
    value_eq x e, mul_one]

/-- Inverse images of principal opens are given by the reverse comparison
of numerator with denominator. The numerator is nonzero on this locus. -/
theorem preimage_basicOpen (hd : d ∈ I) (z : Ring I d)
    {n : ℕ} {a : R} (e : (algebraMap R _ d) ^ n * z.val = algebraMap R _ a) :
    point hd ⁻¹' (PrimeSpectrum.basicOpen z : Set _) =
      (fun x : domain I d ↦ x.val.val) ⁻¹' basicOpen ((d : B) ^ n) (a : B) := by
  ext x
  rw [Set.mem_preimage, Set.mem_preimage, SetLike.mem_coe, PrimeSpectrum.mem_basicOpen,
    mem_point_iff hd x z e, mem_basicOpen_iff, ← valuation_le_iff, ← valuation_le_iff,
    map_zero, map_pow, not_lt]
  exact ⟨fun h ↦ ⟨h, not_le_of_gt ((pow_pos (pos_iff_ne_zero.mpr x.property.1) n).trans_le h)⟩,
    And.left⟩

theorem continuous_point (hd : d ∈ I) : Continuous (point hd) := by
  rw [PrimeSpectrum.isTopologicalBasis_basic_opens.continuous_iff]
  rintro _ ⟨z, rfl⟩
  obtain ⟨n, y, _, e⟩ := (Ideal.mem_affineBlowup_iff hd).mp z.property
  rw [preimage_basicOpen hd z e]
  exact (isOpen_basicOpen _ _).preimage (continuous_subtypeVal.comp continuous_subtypeVal)

theorem special (hd : d ∈ I) (x : domain I d) {π : R} (hπ : IsTopologicallyNilpotent (π : B)) :
    algebraMap R (Ring I d) π ∈ (point hd x).asIdeal := by
  change value x (algebraMap R _ π) < 1
  rw [value_base]
  exact Valuation.IsContinuous.lt_one_of_isTopologicallyNilpotent
    ((isContinuous_def _).mp ((mem_spa_iff _ _).mp x.val.property).1) hπ

section Realization

variable [IsTopologicalRing B] {π : R}

/-- Horizontal restriction makes the valuation continuous and preserves all
strict comparisons whose upper term survives. In particular all comparisons
against a divisor of a power of the pseudouniformizer survive. -/
theorem realize (hR : IsOpen (R : Set B)) (hπ : IsPseudoUniformizer (π : B))
    {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (v : Valuation R Γ)
    (hle : ∀ a, v a ≤ 1) (h0 : v π ≠ 0) (h1 : v π < 1) :
    ∃ x : spa R, (∀ a b : R, v a ≤ v b → x.val.valuation a ≤ x.val.valuation b) ∧
      ∀ a b : R, x.val.valuation b ≠ 0 →
        (x.val.valuation a < x.val.valuation b ↔ v a < v b) := by
  have := R.isLocalizationAway_of_isOpen hR π hπ.isTopologicallyNilpotent hπ.isUnit
  let w := v.extendToLocalization (S := Submonoid.powers π) (Submonoid.powers_le.mpr h0) B
  have hw (b : R) : w b = v b := Valuation.extendToLocalization_apply_map_apply ..
  have hU : {a : B | w a < 1} ∈ 𝓝 0 := by
    let u := hπ.isUnit.unit
    have hc : Continuous fun a : B ↦ ((u⁻¹ : Bˣ) : B) * a := continuous_const.mul continuous_id
    refine Filter.mem_of_superset (hc.continuousAt.preimage_mem_nhds
      (hR.mem_nhds (by simp))) fun a ha ↦ ?_
    have e : a = π * (((u⁻¹ : Bˣ) : B) * a) := by
      rw [← mul_assoc, hπ.isUnit.mul_val_inv, one_mul]
    rw [Set.mem_ofPred_eq, e, map_mul, hw]
    exact lt_of_le_of_lt (mul_le_mul' le_rfl ((hw ⟨_, ha⟩).trans_le (hle _)))
      (by rw [mul_one]; exact h1)
  let hfg : ∃ J : Ideal B, J.FG ∧ (⊤ : Ideal B).radical = J.radical :=
    ⟨⊤, Ideal.fg_top B, rfl⟩
  let r := w.restrictToIdeal ⊤ hfg
  have hlt (a b : R) (hb : r b ≠ 0) : r a < r b ↔ v a < v b := by
    rw [w.restrictToIdeal_lt_restrictToIdeal_iff ⊤ hfg hb, hw, hw]
  have hm (a b : R) (h : v a ≤ v b) : r a ≤ r b := by
    by_contra! hc
    exact h.not_gt ((hlt b a (ne_of_gt (lt_of_le_of_lt zero_le hc))).mp hc)
  have hs : ofValuation r ∈ spa R := by
    rw [mem_spa_iff, isContinuous_ofValuation_iff]
    refine ⟨w.isContinuous_restrictToIdeal_top hU, fun a ha ↦ ?_⟩
    rw [vle_ofValuation]
    exact hm ⟨a, ha⟩ 1 (by rw [map_one]; exact hle _)
  refine ⟨⟨_, hs⟩, fun a b h ↦ (isEquiv_valuation_ofValuation r).le_iff_le.mpr (hm a b h),
    fun a b hb ↦ ?_⟩
  have he := isEquiv_valuation_ofValuation r
  exact he.lt_iff_lt.trans (hlt a b (fun h ↦ hb (he.eq_zero.mpr h)))

omit [TopologicalSpace B] [IsTopologicalRing B] in
/-- The chart denominator divides the image of every member of the ideal. -/
theorem divides (hd : d ∈ I) {a : R} (ha : a ∈ I) :
    algebraMap R (Ring I d) d ∣ algebraMap R (Ring I d) a := by
  let z := Away.invSelf (S := Localization.Away d) d * algebraMap R _ a
  have he : algebraMap R _ d * z = algebraMap R _ a := by
    unfold z
    rw [← mul_assoc, Away.mul_invSelf, one_mul]
  have hz : z ∈ Ring I d := (Ideal.mem_affineBlowup_iff hd).mpr
    ⟨1, a, by rwa [pow_one], by rwa [pow_one]⟩
  exact ⟨⟨z, hz⟩, Subtype.ext he.symm⟩

open scoped nonZeroDivisors

/-- Realize a prescribed special prime of an arbitrary extension in which
the pseudouniformizer stays regular. This also applies to local direct limits. -/
theorem realize_prime (hR : IsOpen (R : Set B)) (hπ : IsPseudoUniformizer (π : B))
    {C : Type*} [CommRing C] [Algebra R C] (hn : algebraMap R C π ∈ C⁰)
    (p : PrimeSpectrum C) (hp : algebraMap R C π ∈ p.asIdeal) :
    ∃ x : spa R, ∀ a b : R, ∀ z : C, algebraMap R C b * z = algebraMap R C a →
      x.val.valuation a ≤ x.val.valuation b ∧
        (x.val.valuation b ≠ 0 → (x.val.valuation a < x.val.valuation b ↔ z ∈ p.asIdeal)) := by
  obtain ⟨q, hq, hqp⟩ := Ideal.exists_minimalPrimes_le (bot_le : ⊥ ≤ p.asIdeal)
  have : q.IsPrime := hq.isPrime
  obtain ⟨v, hs, hv, hc⟩ := exists_supp_eq_and_valuation_lt_one_iff_mem hqp
  let w := v.valuation.comap (algebraMap R C)
  have h0 : w π ≠ 0 := by
    change v.valuation (algebraMap R C π) ≠ 0
    rw [Ne, ← mem_supp_iff_valuation_eq_zero, hs]
    exact fun h ↦ notMem_nonZeroDivisors_of_mem_mem_minimalPrimes h hq hn
  obtain ⟨x, hx, hx'⟩ := realize hR hπ w (fun a ↦ hv _) h0 ((hc _).mpr hp)
  refine ⟨x, fun a b z he ↦ ?_⟩
  have he' : w a = w b * v.valuation z := by
    change v.valuation (algebraMap R C a) = v.valuation (algebraMap R C b) * _
    rw [← he, map_mul]
  refine ⟨hx a b (by rw [he']; exact (mul_le_mul' le_rfl (hv z)).trans (by rw [mul_one])), fun hb ↦
    ?_⟩
  have hwb : w b ≠ 0 := by
    intro h
    exact hb (by simpa using hx b 0 (by simp [h]))
  rw [hx' a b hb, he', ← hc]
  exact (by simpa only [mul_one] using
    (mul_lt_mul_iff_right₀ (b := v.valuation z) (c := 1) (pos_iff_ne_zero.mpr hwb)))

omit [TopologicalSpace B] [IsTopologicalRing B] in
theorem regular_pi (I : Ideal R) (d : R) (hπ : IsUnit (π : B)) :
    algebraMap R (Ring I d) π ∈ (Ring I d)⁰ :=
  mem_nonZeroDivisors_of_injective (f := (Ring I d).val) Subtype.val_injective
    (IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers d) (Localization.Away d)
      (mem_nonZeroDivisors_of_injective
        (f := R.subtype) Subtype.val_injective hπ.mem_nonZeroDivisors))

omit [IsTopologicalRing B] in
private theorem point_of_comparisons (hd : d ∈ I) (x : domain I d)
    (p : PrimeSpectrum (Ring I d))
    (hx : ∀ a b : R, ∀ z : Ring I d, algebraMap R (Ring I d) b * z = algebraMap R (Ring I d) a →
      x.val.val.valuation b ≠ 0 → (x.val.val.valuation a < x.val.val.valuation b ↔ z ∈ p.asIdeal)) :
    point hd x = p := by
  apply PrimeSpectrum.ext
  apply Ideal.ext
  intro z
  obtain ⟨n, a, _, e⟩ := (Ideal.mem_affineBlowup_iff hd).mp z.property
  rw [mem_point_iff hd x z e]
  have h := hx a (d ^ n) z (by rw [map_pow]; exact Subtype.ext e)
    (by rw [Subring.coe_pow, map_pow]; exact pow_ne_zero _ x.property.1)
  simpa only [Subring.coe_pow, map_pow] using h

omit [IsTopologicalRing B] in
private theorem point_of_realization (hd : d ∈ I) (hπ : IsUnit (π : B))
    (hI : ∃ n : ℕ, π ^ n ∈ I)
    (p : PrimeSpectrum (Ring I d)) (x : spa R)
    (hx : ∀ a b : R, ∀ z : Ring I d, algebraMap R (Ring I d) b * z = algebraMap R (Ring I d) a →
      x.val.valuation a ≤ x.val.valuation b ∧
        (x.val.valuation b ≠ 0 → (x.val.valuation a < x.val.valuation b ↔ z ∈ p.asIdeal))) :
    ∃ y : domain I d, point hd y = p := by
  have hle (a : R) (ha : a ∈ I) : x.val.valuation a ≤ x.val.valuation d := by
    obtain ⟨z, hz⟩ := divides hd ha
    exact (hx a d z hz.symm).1
  have h0 : x.val.valuation d ≠ 0 := by
    obtain ⟨n, hn⟩ := hI
    exact ne_of_gt ((pos_iff_ne_zero.mpr (((hπ.pow n).map x.val.valuation).ne_zero)).trans_le
      (by simpa only [Subring.coe_pow] using hle _ hn))
  refine ⟨⟨x, h0, hle⟩, point_of_comparisons hd ⟨x, h0, hle⟩ p ?_⟩
  exact fun a b z e ↦ (hx a b z e).2

/-- Specializing the prime realization to a subalgebra of an arbitrary ambient ring
keeps its intrinsic semiring and module structures in the comparison formulas. -/
private theorem realize_subalgebra (hR : IsOpen (R : Set B))
    (hπ : IsPseudoUniformizer (π : B)) {L : Type*} [CommRing L] [Algebra R L]
    (C : Subalgebra R L) (hn : algebraMap R C π ∈ C⁰)
    (p : PrimeSpectrum C) (hp : algebraMap R C π ∈ p.asIdeal) :
    ∃ x : spa R, ∀ a b : R, ∀ z : C, algebraMap R C b * z = algebraMap R C a →
      x.val.valuation a ≤ x.val.valuation b ∧
        (x.val.valuation b ≠ 0 → (x.val.valuation a < x.val.valuation b ↔ z ∈ p.asIdeal)) :=
  realize_prime (C := ↥C) hR hπ hn p hp

/-- Every special-fibre prime of the blowup chart occurs as a center,
including when its denominator is a zero divisor in the base. -/
theorem point_surjective (hd : d ∈ I) (hR : IsOpen (R : Set B))
    (hπ : IsPseudoUniformizer (π : B)) (hI : ∃ n : ℕ, π ^ n ∈ I)
    (p : PrimeSpectrum (Ring I d)) (hp : algebraMap R (Ring I d) π ∈ p.asIdeal) :
    ∃ x : domain I d, point hd x = p :=
  (realize_subalgebra hR hπ (Ring I d)
    (regular_pi (π := π) I d hπ.isUnit) p hp).elim
    (point_of_realization hd hπ.isUnit hI p)

theorem range_point (hd : d ∈ I) (hR : IsOpen (R : Set B))
    (hπ : IsPseudoUniformizer (π : B)) (hI : ∃ n : ℕ, π ^ n ∈ I) :
    Set.range (point hd) = {p | algebraMap R (Ring I d) π ∈ p.asIdeal} := by
  ext p
  exact ⟨by rintro ⟨x, rfl⟩; exact special hd x hπ.isTopologicallyNilpotent,
    point_surjective hd hR hπ hI p⟩

end Realization

section Intersection

variable {J : Ideal R} {e : R}

/-- Products of chart generators implement intersections on the adic side. -/
theorem domain_mul (hd : d ∈ I) (he : e ∈ J) :
    domain (I * J) (d * e) = domain I d ∩ domain J e := by
  ext x
  constructor
  · rintro ⟨h, h'⟩
    rw [Subring.coe_mul, map_mul, mul_ne_zero_iff] at h
    refine ⟨⟨h.1, fun a ha ↦ ?_⟩, ⟨h.2, fun b hb ↦ ?_⟩⟩
    · apply (mul_le_mul_iff_left₀ (pos_iff_ne_zero.mpr h.2)).mp
      simpa only [Subring.coe_mul, map_mul] using h' _ (Ideal.mul_mem_mul ha he)
    apply (mul_le_mul_iff_right₀ (pos_iff_ne_zero.mpr h.1)).mp
    simpa only [Subring.coe_mul, map_mul] using h' _ (Ideal.mul_mem_mul hd hb)
  rintro ⟨⟨h, h'⟩, ⟨g, g'⟩⟩
  refine ⟨by rw [Subring.coe_mul, map_mul]; exact mul_ne_zero h g, fun a ha ↦ ?_⟩
  rw [Subring.coe_mul, map_mul]
  refine Submodule.mul_induction_on ha (fun b hb c hc ↦ ?_) (fun b c hb hc ↦ ?_)
  · rw [Subring.coe_mul, map_mul]
    exact mul_le_mul' (h' b hb) (g' c hc)
  rw [Subring.coe_add]
  exact x.val.valuation.map_add_le hb hc

/-- Every chart homomorphism over the base identifies these centers on
the overlap. This applies equally to face maps and product refinements. -/
theorem compatible (hd : d ∈ I) (he : e ∈ J)
    (φ : Ring I d →ₐ[R] Ring J e) {x : spa R}
    (hx : x ∈ domain I d) (hy : x ∈ domain J e) :
    PrimeSpectrum.comap φ.toRingHom (point he ⟨x, hy⟩) = point hd ⟨x, hx⟩ := by
  apply PrimeSpectrum.ext
  ext z
  obtain ⟨n, a, _, hz⟩ := (Ideal.mem_affineBlowup_iff hd).mp z.property
  have heq : algebraMap R (Ring I d) d ^ n * z = algebraMap R (Ring I d) a := Subtype.ext hz
  have heq' := congrArg φ heq
  rw [map_mul, map_pow, φ.commutes, φ.commutes] at heq'
  have hv := congrArg (fun w : Ring J e ↦ value ⟨x, hy⟩ w.val) heq'
  change value ⟨x, hy⟩ (algebraMap R _ d ^ n * (φ z).val) =
    value ⟨x, hy⟩ (algebraMap R _ a) at hv
  rw [map_mul, map_pow, value_base, value_base] at hv
  change value ⟨x, hy⟩ (φ z).val < 1 ↔ _
  rw [mem_point_iff hd _ z hz]
  rw [← mul_lt_mul_iff_right₀ (pow_pos (pos_iff_ne_zero.mpr hx.1) n), mul_one]
  exact iff_of_eq (congrArg (· < x.val.valuation d ^ n) hv)

end Intersection

section Cover

variable {α β : Type*} (f : α → R)

private theorem span_bound (x : spa R) (h : ∀ i, x.val.valuation (f i) ≤ x.val.valuation d)
    (a : R) (ha : a ∈ ideal f) : x.val.valuation a ≤ x.val.valuation d := by
  induction ha using Submodule.span_induction with
  | mem b hb => obtain ⟨i, rfl⟩ := hb; exact h i
  | zero => simp
  | add b c _ _ hb hc => exact x.val.valuation.map_add_le hb hc
  | smul b c _ hc =>
    rw [smul_eq_mul, Subring.coe_mul, map_mul]
    exact (mul_le_mul' (valuation_le_one_of_mem_spa x.property b.property) hc).trans
      (by rw [one_mul])

theorem mem_domain_iff (x : spa R) :
    x ∈ domain (ideal f) d ↔ x.val.valuation d ≠ 0 ∧
      ∀ i, x.val.valuation (f i) ≤ x.val.valuation d :=
  and_congr_right fun _ ↦ ⟨fun h i ↦ h _ (Ideal.subset_span ⟨i, rfl⟩), span_bound f x⟩

theorem domain_rational [Fintype α] [DecidableEq B] (d : R) :
    domain (ideal f) d = Subtype.val ⁻¹'
      rationalSubset R (Finset.univ.image (fun i ↦ (f i : B))) (d : B) := by
  ext x
  rw [mem_domain_iff, Set.mem_preimage, mem_rationalSubset_iff]
  simp only [x.property, true_and, ← valuation_le_iff, map_zero, nonpos_iff_eq_zero,
    Finset.forall_mem_image, Finset.mem_univ, true_implies]
  exact and_comm

theorem open_domain [Finite α] (d : R) : IsOpen (domain (ideal f) d) := by
  classical
  let := Fintype.ofFinite α
  rw [domain_rational]
  exact isOpen_val_preimage_rationalSubset _ _ _

theorem cover [Fintype α] [Nonempty α] {π : R} (hπ : IsUnit (π : B))
    (hf : Admissible f π) (x : spa R) :
    ∃ i, x ∈ domain (ideal f) (f i) := by
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_max_image (fun i ↦ x.val.valuation (f i : B))
    Finset.univ_nonempty
  have hm (j : α) := hi j (Finset.mem_univ j)
  refine ⟨i, (mem_domain_iff _ _).mpr ⟨?_, hm⟩⟩
  intro h0
  obtain ⟨n, hn⟩ := hf
  have h := span_bound f (d := f i) x hm _ hn
  rw [Subring.coe_pow, h0, nonpos_iff_eq_zero] at h
  exact ((hπ.pow n).map x.val.valuation).ne_zero h

/-- Every Huber rational domain comes from one chart on an admissible
blowup, using the small finite indexing types of the cohomology criterion. -/
theorem rational_eq_domain [SeparatelyContinuousMul B] {π : R}
    (hR : IsOpen (R : Set B)) (hπ : IsPseudoUniformizer (π : B))
    (T : Finset B) (s : B) (hT : IsOpen ((Ideal.span (T : Set B) : Ideal B) : Set B)) :
    ∃ (n : ℕ) (g : Fin n → R) (i : Fin n), Admissible g π ∧
      (Subtype.val ⁻¹' rationalSubset R T s : Set (spa R)) = domain (ideal g) (g i) := by
  classical
  obtain ⟨N, U, a, hU, ha, he⟩ :=
    R.exists_rationalSubset_eq_insert_pseudoUniformizer_pow hR hπ T s hT
  let V := insert a (insert ((π : B) ^ N) U)
  have hv (b : V) : b.val ∈ R := by
    rcases Finset.mem_insert.mp b.property with h | h
    · exact h.symm ▸ ha
    exact hU _ h
  let e := (Fintype.equivFin V).symm
  let g := fun i ↦ (⟨(e i).val, hv (e i)⟩ : R)
  have hg (b : B) (hb : b ∈ V) : ∃ i, (g i : B) = b := by
    obtain ⟨i, hi⟩ := e.surjective ⟨b, hb⟩
    exact ⟨i, congrArg Subtype.val hi⟩
  obtain ⟨i, hi⟩ := hg a (Finset.mem_insert_self ..)
  obtain ⟨j, hj⟩ := hg ((π : B) ^ N) (by simp [V])
  refine ⟨_, g, i, ⟨N, Ideal.subset_span ⟨j, Subtype.ext hj⟩⟩, ?_⟩
  rw [he, ← rationalSubset_insert_self, domain_rational, hi]
  have eV : Finset.univ.image (fun i ↦ (g i : B)) = V := by
    ext b
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨by rintro ⟨l, rfl⟩; exact (e l).property, hg b⟩
  rw [eV]

/-- The tuple domain is exactly the corresponding finite intersection. -/
theorem domain_tuple {k : ℕ} (t : Fin k → α) :
    domain (ideal f ^ k) (den f t) = ⋂ i, domain (ideal f) (f (t i)) := by
  induction k with
  | zero =>
    ext x
    rw [Set.mem_iInter]
    simp [domain, den]
    exact fun a ha ↦ valuation_le_one_of_mem_spa x.property ha
  | succ k ih =>
    rw [pow_succ', split f t 0,
      domain_mul (Ideal.subset_span (Set.mem_range_self _)) (den_mem f _), ih]
    ext x
    rw [Set.mem_inter_iff, Set.mem_iInter, Set.mem_iInter, Fin.forall_fin_succ]
    simp

theorem domain_product (h : β → R) {k : ℕ} (t : Fin k → α × β) :
    domain (ideal (combine f h) ^ k) (den (combine f h) t) =
      domain (ideal f ^ k) (den f (Prod.fst ∘ t)) ∩
        domain (ideal h ^ k) (den h (Prod.snd ∘ t)) := by
  rw [den_product, show ideal (combine f h) = ideal f * ideal h from span_combine f h,
    mul_pow, domain_mul (den_mem f _) (den_mem h _)]

theorem chart_range [IsTopologicalRing B] {π : R} (hR : IsOpen (R : Set B))
    (hπ : IsPseudoUniformizer (π : B)) (hf : Admissible f π) {k : ℕ} (t : Fin k → α) :
    Set.range (point (den_mem f t)) = {p | algebraMap R (chart f t) π ∈ p.asIdeal} := by
  obtain ⟨n, hn⟩ := hf
  exact range_point _ hR hπ ⟨n * k, by rw [pow_mul]; exact Ideal.pow_mem_pow hn k⟩

/-- The restriction used in the Čech differential acts on the chart rings. -/
def faceHom {k : ℕ} (t : Fin (k + 1) → α) (i : Fin (k + 1)) :
    chart f (t ∘ i.succAbove) →ₐ[R] chart f t where
  toRingHom := ((face f t i).comp (chart f _).val.toRingHom).codRestrict (chart f t)
    (fun z ↦ face_regular f t i z.property)
  commutes' a := Subtype.ext (face_map f t i a)

/-- The full product refinement acts on the chart rings, before taking
cochains or cohomology. -/
def projectHom (h : β → R) {k : ℕ} (t : Fin k → α × β) :
    chart f (Prod.fst ∘ t) →ₐ[R] chart (combine f h) t where
  toRingHom := ((project f h t).comp (chart f _).val.toRingHom).codRestrict _ (by
    intro z
    obtain ⟨n, a, ha, he⟩ := (Ideal.mem_affineBlowup_iff (den_mem f _)).mp z.property
    rw [Ideal.mem_affineBlowup_iff (den_mem (combine f h) t)]
    refine ⟨n, a * den h (Prod.snd ∘ t) ^ n, ?_, ?_⟩
    · rw [show ideal (combine f h) = ideal f * ideal h from span_combine f h, mul_pow, mul_pow]
      exact Ideal.mul_mem_mul ha (Ideal.pow_mem_pow (den_mem h _) _)
    have e := congrArg (project f h t) he
    rw [map_mul, map_pow, project_map, project_map] at e
    change algebraMap R _ _ ^ n * project f h t z.val = _
    rw [congrArg (algebraMap R (Loc (combine f h) t)) (den_product f h t),
      map_mul, mul_pow, mul_right_comm, e, map_mul, map_pow])
  commutes' a := Subtype.ext (project_map f h t a)

theorem comap_face_point {k : ℕ} (t : Fin (k + 1) → α) (i : Fin (k + 1))
    {x : spa R} (hx : x ∈ domain (ideal f ^ (k + 1)) (den f t)) :
    ∃ hy : x ∈ domain (ideal f ^ k) (den f (t ∘ i.succAbove)),
      PrimeSpectrum.comap (faceHom f t i).toRingHom (point (den_mem f t) ⟨x, hx⟩) =
        point (den_mem f _) ⟨x, hy⟩ := by
  have hy := hx
  rw [domain_tuple, Set.mem_iInter] at hy
  exact ⟨by rw [domain_tuple, Set.mem_iInter]; exact fun j ↦ hy _,
    compatible _ _ (faceHom f t i) _ _⟩

theorem comap_project_point (h : β → R) {k : ℕ} (t : Fin k → α × β)
    {x : spa R} (hx : x ∈ domain (ideal (combine f h) ^ k) (den (combine f h) t)) :
    ∃ hy : x ∈ domain (ideal f ^ k) (den f (Prod.fst ∘ t)),
      PrimeSpectrum.comap (projectHom f h t).toRingHom
        (point (den_mem (combine f h) t) ⟨x, hx⟩) = point (den_mem f _) ⟨x, hy⟩ := by
  have hy := hx
  rw [domain_product] at hy
  exact ⟨hy.1, compatible _ _ (projectHom f h t) _ _⟩

end Cover

end Center
end ScottishThirtyNine.Charts
end
