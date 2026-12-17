module

public import TauCeti.RingTheory.Perfectoid.Field
import TauCeti.Analysis.Normed.Field.Basic
import Mathlib.Tactic.Ring

/-! # Perfectoidness of weighted extensions

An integral monomial need not have a bounded coefficient and a bounded
monomial separately. Rescale to a bounded coefficient and a p-th power
whose product with p is small. The root of the product is then bounded.
-/

@[expose] public section
noncomputable section
namespace ScottishThirtyTwo.Weighted
open TauCeti TauCeti.Huber TauCeti.Perfectoid Topology

variable {p : ℕ} [hp : Fact p.Prime]

/-- Approximate roots on generators of a dense subring suffice. -/
theorem of_generators {B : Type*} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B] [IsUniform B]
    (s : powerBoundedSubring B) (hs : IsPseudoUniformizer (s : B))
    (hd : s ^ p ∣ (p : powerBoundedSubring B)) (S : Set (powerBoundedSubring B))
    (hg : Dense (Subring.closure S : Set (powerBoundedSubring B)))
    (hr : ∀ x ∈ S, ∃ y : powerBoundedSubring B, s ^ p ∣ x - y ^ p) :
    IsPerfectoidTateRing p B := by
  let R := powerBoundedSubring B
  let I := Ideal.span ({s ^ p} : Set R)
  let q := Ideal.Quotient.mk I
  have eq (a b : R) : q a = q b ↔ s ^ p ∣ a - b :=
    Ideal.Quotient.eq.trans Ideal.mem_span_singleton
  apply IsPerfectoidTateRing.of_surjective s hs hd
  intro a
  rcases subsingleton_or_nontrivial (R ⧸ I) with h | h
  · exact ⟨0, (eq _ _).mp (Subsingleton.elim _ _)⟩
  have : CharP (R ⧸ I) p := (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
    rw [← map_natCast q]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hd))
  have hl : Subring.closure S ≤ (frobenius (R ⧸ I) p).range.comap q := by
    apply Subring.closure_le.mpr
    intro x hx
    obtain ⟨y, hy⟩ := hr x hx
    exact ⟨q y, by rw [frobenius_def, ← map_pow]; exact ((eq _ _).mpr hy).symm⟩
  have hw : IsUnit ((s ^ p : R) : B) := hs.isUnit.pow p
  have ho : IsOpen {x : R | (x : B) - (a : B) ∈
      (fun t : B ↦ ((s ^ p : R) : B) * t) '' (R : Set B)} :=
    (hw.isOpenMap_smul _ (isOpen_powerBoundedSubring B)).preimage
      (continuous_subtypeVal.sub continuous_const)
  obtain ⟨b, hb, k, hk, he⟩ := hg.exists_mem_open ho ⟨a, 0, R.zero_mem, by simp⟩
  have hba : q b = q a := (eq _ _).mpr ⟨⟨k, hk⟩, Subtype.ext he.symm⟩
  obtain ⟨y, hy⟩ := hl hb
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨w, (eq _ _).mp ?_⟩
  rw [map_pow, ← hba]
  exact hy.symm

variable {K A B : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [IsPerfectoidField p K] [NormedCommRing A] [NormedAlgebra K A] [IsTateRing A]
    [CompleteSpace A] [IsPerfectoidTateRing p A] [NormedCommRing B] [NormedAlgebra K B]
    [IsTateRing B] [CompleteSpace B]

include hp in
/-- A scalar of suitable size. No restriction on the positive real weight r. -/
theorem scale {r : ℝ} (hr : 0 < r) {δ : K} (hd : ‖δ‖ < 1) :
    ∃ c : K, r ≤ ‖c‖ ^ p ∧ ‖δ‖ * ‖c‖ ^ p ≤ r := by
  obtain ⟨b, hb, hb'⟩ : ∃ b : K, 1 < ‖b‖ ∧ ‖δ‖ * ‖b‖ ≤ 1 := by
    by_cases he : δ = 0
    · obtain ⟨b, hb, _⟩ := IsPerfectoidField.exists_one_lt_norm_lt p (K := K)
        (show (1 : ℝ) < 2 by norm_num)
      exact ⟨b, hb, by simp [he]⟩
    have h := norm_pos_iff.mpr he
    obtain ⟨b, hb, hb'⟩ := IsPerfectoidField.exists_one_lt_norm_lt p (K := K)
      (one_lt_inv₀ h |>.mpr hd)
    exact ⟨b, hb, by
      have ht := mul_le_mul_of_nonneg_left hb'.le h.le
      rwa [mul_inv_cancel₀ h.ne'] at ht⟩
  obtain ⟨n, hn, hn'⟩ := exists_mem_Ico_zpow hr hb
  obtain ⟨c, hc⟩ := IsPerfectoidField.exists_norm_pow_eq (p := p) (b ^ (n + 1))
  rw [norm_zpow] at hc
  refine ⟨c, hn'.le.trans hc.ge, ?_⟩
  rw [hc, zpow_add_one₀ (zero_lt_one.trans hb).ne', mul_left_comm]
  exact (mul_le_of_le_one_right (zpow_pos (zero_lt_one.trans hb) _).le hb').trans hn

variable (f : A →ₐ[K] B) (hf : Continuous f)

omit [IsUltrametricDist K] [CompleteSpace K] [IsPerfectoidField p K] [CompleteSpace B] in
include hf in
theorem scaled_root (s : powerBoundedSubring B) (x : powerBoundedSubring B)
    (a : powerBoundedSubring A) (z : B) (hx : (x : B) = f a * z ^ p)
    (e : powerBoundedSubring B) (he : (p : B) * z ^ p = (s : B) ^ p * e) :
    ∃ y : powerBoundedSubring B, s ^ p ∣ x - y ^ p := by
  obtain ⟨b, d, hb⟩ := IsPerfectoidTateRing.exists_natCast_dvd_sub_pow (p := p) a
  have hab : (a : A) - (b : A) ^ p = (p : A) * d := by
    simpa using congrArg (fun t : powerBoundedSubring A ↦ (t : A)) hb
  obtain ⟨u, hu⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  have hfd : IsPowerBounded (f d) :=
    (mem_powerBoundedSubring.mp d.property).map_of_isPseudoUniformizer hu hf.continuousAt
  let r : powerBoundedSubring B := e * ⟨f d, mem_powerBoundedSubring.mpr hfd⟩
  have h : (x : B) - (f b * z) ^ p = (s : B) ^ p * (r : B) := by
    rw [hx, mul_pow, ← sub_mul, ← map_pow, ← map_sub, hab, map_mul, map_natCast,
      mul_right_comm, he, mul_assoc]
    rfl
  have hy : IsPowerBounded (f b * z) := by
    apply IsPowerBounded.of_pow hp.out.ne_zero
    rw [← sub_sub_cancel (x : B) ((f b * z) ^ p), h]
    apply mem_powerBoundedSubring.mp
    exact (powerBoundedSubring B).sub_mem x.property
      ((powerBoundedSubring B).mul_mem ((powerBoundedSubring B).pow_mem s.property p) r.property)
  exact ⟨⟨_, mem_powerBoundedSubring.mpr hy⟩, r, Subtype.ext h⟩

/-- The generators in a weighted group algebra with p-divisible exponents.
The coefficient and the monomial can both have arbitrary real size. -/
def terms (p : ℕ) : Set (powerBoundedSubring B) :=
  {x | ∃ (a : A) (t : B), (x : B) = f a * t ^ p ∧ ‖a‖ * ‖t ^ p‖ ≤ 1}

include hf hp in
/-- Perfectoidness of an extension generated densely on integral elements
by weighted monomials. The weights need not belong to the value group.
This applies with the monomial t at exponent q/p. -/
theorem perfectoid [IsUniform B]
    (hg : Dense (Subring.closure (terms f p) : Set (powerBoundedSubring B))) :
    IsPerfectoidTateRing p B := by
  obtain ⟨π, hπ, hπ', hpπ⟩ := NormedField.exists_lt_norm_pow_of_forall_exists_one_lt_norm_lt
    (fun _ h ↦ IsPerfectoidField.exists_one_lt_norm_lt p (K := K) h)
    (IsPerfectoidField.norm_natCast_lt_one p K) p
  have hu : IsPseudoUniformizer π :=
    isPseudoUniformizer_iff_norm_lt_one.mpr ⟨norm_pos_iff.mp hπ, hπ'⟩
  let δ := (p : K) / π ^ p
  have hd : ‖δ‖ < 1 := by
    unfold δ
    rw [norm_div, norm_pow]
    exact (div_lt_one (pow_pos hπ _)).mpr hpπ
  have hdπ : (p : K) = π ^ p * δ := (mul_div_cancel₀ _ (pow_ne_zero p (norm_pos_iff.mp hπ))).symm
  let j := algebraMap K B
  have hj : Continuous j := continuous_algebraMap K B
  let s : powerBoundedSubring B :=
    ⟨j π, mem_powerBoundedSubring.mpr (isPowerBounded_algebraMap_of_norm_le_one hπ'.le)⟩
  have hs : IsPseudoUniformizer (s : B) := hu.map hj
  have hδ : (p : B) = (s : B) ^ p * j δ := by
    simpa only [map_natCast, map_mul, map_pow] using congrArg j hdπ
  apply of_generators s hs (p := p)
    ⟨⟨j δ, mem_powerBoundedSubring.mpr (isPowerBounded_algebraMap_of_norm_le_one hd.le)⟩,
      Subtype.ext hδ⟩ _ hg
  rintro x ⟨a, t, hx, ht⟩
  by_cases ha : a = 0
  · have h0 : x = 0 := Subtype.ext (by simpa [ha] using hx)
    exact ⟨0, by rw [h0, zero_pow hp.out.ne_zero, sub_zero]; exact dvd_zero _⟩
  obtain ⟨c, hc, hc'⟩ := scale (p := p) (norm_pos_iff.mpr ha) hd
  have hc0 : 0 < ‖c‖ ^ p := (norm_pos_iff.mpr ha).trans_le hc
  have hcne : c ^ p ≠ 0 := norm_pos_iff.mp (by rwa [norm_pow])
  have ha' : ‖(c ^ p)⁻¹ • a‖ ≤ 1 := by
    rw [norm_smul, norm_inv, norm_pow, ← div_eq_inv_mul]
    exact (div_le_one hc0).mpr hc
  have ht' : ‖δ • (c • t) ^ p‖ ≤ 1 := by
    rw [norm_smul, smul_pow, norm_smul, norm_pow, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hc' (norm_nonneg _)).trans ht
  refine scaled_root f hf s x
    ⟨_, mem_powerBoundedSubring.mpr (IsPowerBounded.of_norm_le_one ha')⟩ (c • t) ?_
    ⟨_, mem_powerBoundedSubring.mpr (IsPowerBounded.of_norm_le_one ht')⟩ ?_
  · change (x : B) = f ((c ^ p)⁻¹ • a) * (c • t) ^ p
    rw [hx, map_smul, smul_pow, smul_mul_assoc, mul_smul_comm, inv_smul_smul₀ hcne]
  · change _ = (s : B) ^ p * (δ • (c • t) ^ p)
    rw [hδ, mul_assoc, Algebra.smul_def δ]

open Filter

include hp in
/-- A weighted series expansion gives the integral density needed above.
Neither a radius in the value group nor uniqueness of expansion is required. -/
theorem perfectoid_of_expansions {I : Type*} (T : I → B)
    (hT : ∀ i, ∃ t : B, T i = t ^ p) (hB : IsPowMul (‖·‖ : B → ℝ))
    (hc : ∀ a, ‖f a‖ ≤ ‖a‖)
    (hex : ∀ x : B, ∃ a : I → A, HasSum (fun i ↦ f (a i) * T i) x ∧
      ∀ i, ‖a i‖ * ‖T i‖ ≤ ‖x‖) : IsPerfectoidTateRing p B := by
  obtain ⟨u, hu⟩ := IsTateRing.exists_isPseudoUniformizer (A := B)
  have : IsUniform B := IsUniform.of_isPowMul hu hB
  have hl : LipschitzWith 1 f := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, NNReal.coe_one, one_mul]
    exact hc _
  apply perfectoid f hl.continuous
  intro x
  have hx := (hu.isPowerBounded_iff_norm_le_one hB).mp (mem_powerBoundedSubring.mp x.property)
  obtain ⟨a, hs, ha⟩ := hex x
  have hb (i : I) : ‖f (a i) * T i‖ ≤ 1 :=
    (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right (hc _) (norm_nonneg _)).trans
      ((ha i).trans hx))
  let b : I → powerBoundedSubring B := fun i ↦
    ⟨_, mem_powerBoundedSubring.mpr (IsPowerBounded.of_norm_le_one (hb i))⟩
  have hmem (i : I) : b i ∈ terms f p := by
    obtain ⟨t, ht⟩ := hT i
    exact ⟨a i, t, by rw [← ht], by rw [← ht]; exact (ha i).trans hx⟩
  have hsum : Tendsto (fun s : Finset I ↦ ∑ i ∈ s, b i) atTop (𝓝 x) := by
    apply tendsto_subtype_rng.mpr
    change Tendsto (fun s : Finset I ↦ (powerBoundedSubring B).subtype (∑ i ∈ s, b i))
      atTop (𝓝 (x : B))
    simp only [map_sum]
    exact hs
  exact mem_closure_of_tendsto hsum (Eventually.of_forall fun s ↦
    (Subring.closure (terms f p)).sum_mem (fun i _ ↦ Subring.subset_closure (hmem i)))

end ScottishThirtyTwo.Weighted
end
