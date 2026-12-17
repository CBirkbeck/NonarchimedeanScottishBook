module

public import LocalPerfectoid.Questions.Q39.Center
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.RationalSubset.Basis
public import TauCeti.Topology.Spectral.ProConstructible
public import TauCeti.Topology.Spectral.SpectralMap
import TauCeti.RingTheory.Valuation.Continuous.TopologicallyNilpotent

/-! # Compatible special-fibre centers on all affine blowup charts

We use all finitely generated admissible ideals with all their chart
denominators. The compatibility conditions in `Compatible` involve only
primes, principal opens and the algebra maps of product charts.
`Index.overlap_away` checks the localization for two charts of the same
ideal, including when there are zero divisors. Spectrality of the center
maps makes each prescribed fiber closed in the constructible topology.
Finite compatibility and compactness then give existence. The chart
domains form a basis, which gives uniqueness and the homeomorphism.
-/

@[expose] public section
noncomputable section

namespace ScottishThirtyNine.Charts.Center
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum Topology IsLocalization
open scoped Classical
universe v
variable {B : Type v} [CommRing B] [TopologicalSpace B] {R : Subring B}
  {π : R} {I J : Ideal R} {d e : R}

section Charts

omit [TopologicalSpace B] in
private theorem asGenerators {I : Ideal R} (h : I.FG) :
    ∃ (ι : Type v) (_ : Fintype ι) (f : ι → R), ideal f = I := by
  obtain ⟨s, hs, e⟩ := Submodule.fg_def.mp h
  exact ⟨s, hs.fintype, Subtype.val, by rw [ideal, Subtype.range_val]; exact e⟩

/-- A chart of an admissible blowup, allowing any element of the
finitely generated ideal as the denominator. -/
structure Index (π : R) where
  I : Ideal R
  fg : I.FG
  adm : ∃ n : ℕ, π ^ n ∈ I
  d : R
  mem : d ∈ I

namespace Index

abbrev C (u : Index π) := Ring u.I u.d
abbrev Spec (u : Index π) := PrimeSpectrum u.C
abbrev U (u : Index π) := domain u.I u.d

def prod (u v : Index π) : Index π where
  I := u.I * v.I
  fg := u.fg.mul v.fg
  adm := by
    obtain ⟨m, hm⟩ := u.adm
    obtain ⟨n, hn⟩ := v.adm
    exact ⟨m + n, by rw [pow_add]; exact Ideal.mul_mem_mul hm hn⟩
  d := u.d * v.d
  mem := Ideal.mul_mem_mul u.mem v.mem

theorem U_prod (u v : Index π) : (u.prod v).U = u.U ∩ v.U := domain_mul u.mem v.mem

omit [TopologicalSpace B] in
private theorem map_exists (u w : Index π) (he : e ∈ J) (heq : w.I = u.I * J)
    (hd : w.d = u.d * e) : Nonempty (u.C →ₐ[R] w.C) := by
  let φ : Localization.Away u.d →+* Localization.Away w.d :=
    Away.lift u.d (Away.isUnit_of_dvd w.d (dvd_of_mul_right_eq e hd.symm))
  have hφ (a : R) : φ (algebraMap R _ a) = algebraMap R _ a := Away.lift_eq _ _ _
  have hm (z : u.C) : φ z.val ∈ w.C := by
    obtain ⟨n, a, ha, hz⟩ := (Ideal.mem_affineBlowup_iff u.mem).mp z.property
    refine (Ideal.mem_affineBlowup_iff w.mem).mpr ⟨n, a * e ^ n, ?_, ?_⟩
    · rw [heq, mul_pow]
      exact Ideal.mul_mem_mul ha (Ideal.pow_mem_pow he n)
    have h := congrArg φ hz
    rw [map_mul, map_pow, hφ, hφ] at h
    rw [congrArg (algebraMap R (Localization.Away w.d)) hd, map_mul, mul_pow, mul_right_comm,
      h, map_mul, map_pow]
  exact ⟨{ toRingHom := (φ.comp u.C.val.toRingHom).codRestrict w.C hm
           commutes' := fun a ↦ Subtype.ext (hφ a) }⟩

omit [TopologicalSpace B] in
theorem left_map (u v : Index π) : Nonempty (u.C →ₐ[R] (u.prod v).C) :=
  map_exists u _ v.mem rfl rfl

omit [TopologicalSpace B] in
theorem right_map (u v : Index π) : Nonempty (v.C →ₐ[R] (u.prod v).C) :=
  map_exists v _ u.mem (mul_comm _ _) (mul_comm _ _)

variable (u : Index π)

theorem open_U : IsOpen u.U := by
  obtain ⟨ι, _, f, e⟩ := asGenerators u.fg
  unfold U
  rw [← e]
  exact open_domain f _

variable [IsTopologicalRing B] [IsTateRing B]

theorem compact_U (hπ : IsUnit (π : B)) : IsCompact u.U := by
  obtain ⟨n, hn⟩ := u.adm
  obtain ⟨ι, _, f, e⟩ := asGenerators u.fg
  unfold U
  rw [← e, domain_rational]
  apply isCompact_of_mem_spaRationalFamily
  apply mem_spaRationalFamily_iff.mpr
  refine ⟨_, _, ?_, rfl⟩
  have h : (π : B) ^ n ∈ Ideal.span
      ((Finset.univ.image (fun i ↦ (f i : B)) : Finset B) : Set B) := by
    rw [← Subring.coe_pow]
    rw [← e] at hn
    generalize π ^ n = y at hn ⊢
    induction hn using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact Ideal.subset_span (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    | zero => simp
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul a x _ hx => exact Ideal.mul_mem_left _ (a : B) hx
  rw [Ideal.eq_top_of_isUnit_mem _ h (hπ.pow n)]
  exact isOpen_univ

theorem spectral_point (hπ : IsUnit (π : B)) : IsSpectralMap (point u.mem) := by
  refine isSpectralMap_of_isTopologicalBasis PrimeSpectrum.isTopologicalBasis_basic_opens
    (continuous_point u.mem) ?_
  rintro _ ⟨z, rfl⟩
  obtain ⟨n, a, _, he⟩ := (Ideal.mem_affineBlowup_iff u.mem).mp z.property
  obtain ⟨m, hm⟩ := u.adm
  let T : Finset B := {(u.d : B) ^ n, ((π : B) ^ m) ^ n}
  let V : Set (spa R) := Subtype.val ⁻¹' rationalSubset R T a
  have hv : V ∈ spaRationalFamily R :=
    val_preimage_rationalSubset_mem_spaRationalFamily_of_isUnit_mem R
      (show ((π : B) ^ m) ^ n ∈ T by simp [T]) ((hπ.pow m).pow n)
  have eq : point u.mem ⁻¹' (PrimeSpectrum.basicOpen z : Set _) =
      (Subtype.val : u.U → spa R) ⁻¹' V := by
    rw [preimage_basicOpen _ _ he]
    ext x
    simp only [V, Set.mem_preimage, mem_basicOpen_iff, mem_rationalSubset_iff,
      x.val.property, true_and, T, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq,
      ← valuation_le_iff, map_pow, map_zero]
    have h := x.property.2 _ hm
    rw [Subring.coe_pow, map_pow] at h
    exact ⟨fun h' ↦ ⟨⟨h'.1, (pow_le_pow_left₀ zero_le h n).trans h'.1⟩, h'.2⟩,
      fun h' ↦ ⟨h'.1.1, h'.2⟩⟩
  rw [eq]
  exact ((u.compact_U hπ).isProConstructible u.open_U).isSpectralMap_subtypeVal
    |>.isCompact_preimage_of_isOpen (isOpen_val_preimage_rationalSubset ..)
      (isCompact_of_mem_spaRationalFamily hv)

def fiber (p : u.Spec) : Set (spa R) := Subtype.val '' (point u.mem ⁻¹' {p})

theorem closed_fiber (hπ : IsUnit (π : B)) (p : u.Spec) : IsProConstructible (u.fiber p) := by
  have hu := (u.compact_U hπ).isProConstructible u.open_U
  have := hu.spectralSpace
  exact ((isProConstructible_singleton p).preimage (u.spectral_point hπ)).image
    hu.isSpectralMap_subtypeVal

end Index
end Charts

namespace Index

omit [TopologicalSpace B] in
theorem fraction_exists (u : Index π) {n : ℕ} {a : R} (ha : a ∈ u.I ^ n) :
    ∃ z : u.C, algebraMap R u.C u.d ^ n * z = algebraMap R u.C a := by
  let z := (Away.invSelf (S := Localization.Away u.d) u.d) ^ n * algebraMap R _ a
  have e : algebraMap R _ u.d ^ n * z = algebraMap R _ a := by
    unfold z
    rw [← mul_assoc, ← mul_pow, Away.mul_invSelf, one_pow, one_mul]
  exact ⟨⟨z, (Ideal.mem_affineBlowup_iff u.mem).mpr ⟨n, a, ha, e⟩⟩, Subtype.ext e⟩

omit [TopologicalSpace B] in
private theorem product_regular (u v : Index π) :
    IsRegular (algebraMap R (u.prod v).C u.d * algebraMap R (u.prod v).C v.d) := by
  rw [← map_mul]
  exact Ideal.isRegular_algebraMap_affineBlowup (a := (u.prod v).d)

omit [TopologicalSpace B] in
theorem left_unique (u v : Index π) (φ ψ : u.C →ₐ[R] (u.prod v).C) : φ = ψ := by
  apply AlgHom.ext
  intro x
  obtain ⟨n, a, _, he⟩ := Ideal.exists_pow_mul_eq_algebraMap_affineBlowup u.mem x
  have hl := congrArg φ he
  have hr := congrArg ψ he
  rw [map_mul, map_pow, φ.commutes, φ.commutes] at hl
  rw [map_mul, map_pow, ψ.commutes, ψ.commutes] at hr
  exact ((product_regular u v).of_mul_left.pow n).left (hl.trans hr.symm)

omit [TopologicalSpace B] in
private theorem killed (u v : Index π) (φ : u.C →ₐ[R] (u.prod v).C)
    {r : u.C} (hr : algebraMap R u.C u.d * r = algebraMap R u.C v.d)
    {z : u.C} (h : φ z = 0) : ∃ m : ℕ, r ^ m * z = 0 := by
  obtain ⟨n, a, _, he⟩ := Ideal.exists_pow_mul_eq_algebraMap_affineBlowup u.mem z
  have h0 := congrArg φ he
  rw [map_mul, h, mul_zero, φ.commutes, ← map_zero (algebraMap R (u.prod v).C)] at h0
  obtain ⟨m, hm⟩ := Away.exists_of_eq (S := Localization.Away (u.prod v).d) (u.prod v).d
    (a := a) (b := 0) (congrArg Subtype.val h0.symm)
  rw [mul_zero] at hm
  have h' := congrArg (algebraMap R u.C) hm
  change algebraMap R u.C ((u.d * v.d) ^ m * a) = algebraMap R u.C 0 at h'
  rw [map_mul, map_pow, map_mul, map_zero, ← he, ← hr] at h'
  refine ⟨m, ?_⟩
  have hu : IsRegular (algebraMap R u.C u.d) := Ideal.isRegular_algebraMap_affineBlowup
  apply (hu.pow (m + m + n)).left
  change algebraMap R u.C u.d ^ (m + m + n) * (r ^ m * z) = algebraMap R u.C u.d ^ (m + m + n) * 0
  rw [mul_zero, ← h']
  ring

omit [TopologicalSpace B] in
/-- The overlap ring on two charts of one blowup is exactly the
localization of the first at the fraction with the second denominator
as numerator. This holds even for zero divisors. -/
theorem overlap_away (u v : Index π) (hi : u.I = v.I)
    (φ : u.C →ₐ[R] (u.prod v).C) {r : u.C}
    (hr : algebraMap R u.C u.d * r = algebraMap R u.C v.d) :
    letI := φ.toRingHom.toAlgebra
    Away r ↥(u.prod v).C := by
  let := φ.toRingHom.toAlgebra
  have hreg := (product_regular u v).of_mul_left
  have hf := congrArg φ hr
  rw [map_mul, φ.commutes, φ.commutes] at hf
  refine Away.mk r ?_ ?_ ?_
  · obtain ⟨ψ⟩ := u.right_map v
    obtain ⟨s, hs⟩ := divides v.mem (show u.d ∈ v.I from hi ▸ u.mem)
    have hg := congrArg ψ hs
    rw [map_mul, ψ.commutes, ψ.commutes] at hg
    change IsUnit (φ r)
    apply IsUnit.of_mul_eq_one (ψ s)
    apply hreg.left
    change algebraMap R (u.prod v).C u.d * (φ r * ψ s) = algebraMap R (u.prod v).C u.d * 1
    rw [← mul_assoc, hf, mul_one]
    exact hg.symm
  · intro z
    obtain ⟨n, a, ha, hz⟩ := Ideal.exists_pow_mul_eq_algebraMap_affineBlowup (u.prod v).mem z
    change a ∈ (u.I * v.I) ^ n at ha
    rw [← hi, ← pow_two, ← pow_mul] at ha
    obtain ⟨w, hw⟩ := u.fraction_exists ha
    have hφ := congrArg φ hw
    rw [map_mul, map_pow, φ.commutes, φ.commutes] at hφ
    change algebraMap R (u.prod v).C (u.d * v.d) ^ n * z = _ at hz
    rw [map_mul, ← hf] at hz
    refine ⟨n, w, ?_⟩
    change z * φ r ^ n = φ w
    apply (hreg.pow (2 * n)).left
    change algebraMap R (u.prod v).C u.d ^ (2 * n) * (z * φ r ^ n) =
      algebraMap R (u.prod v).C u.d ^ (2 * n) * φ w
    rw [hφ, ← hz]
    ring
  intro a b he
  have he' : φ a = φ b := he
  obtain ⟨m, hm⟩ := killed u v φ hr (z := a - b) ((map_sub φ a b).trans (sub_eq_zero.mpr he'))
  exact ⟨m, sub_eq_zero.mp ((mul_sub (r ^ m) a b).symm.trans hm)⟩

omit [TopologicalSpace B] in
theorem overlap_open (u v : Index π) (hi : u.I = v.I)
    (φ : u.C →ₐ[R] (u.prod v).C) {r : u.C}
    (hr : algebraMap R u.C u.d * r = algebraMap R u.C v.d) :
    IsOpenEmbedding (PrimeSpectrum.comap φ.toRingHom) ∧
      Set.range (PrimeSpectrum.comap φ.toRingHom) = (PrimeSpectrum.basicOpen r : Set _) := by
  let := φ.toRingHom.toAlgebra
  have := overlap_away u v hi φ hr
  exact ⟨PrimeSpectrum.localization_away_isOpenEmbedding _ r,
    PrimeSpectrum.localization_away_comap_range _ r⟩

end Index

abbrev Coordinates (π : R) := ∀ u : Index π, Option u.Spec

/-- In affine coordinates a point specifies a special-fibre prime on each
chart that contains it. The last two clauses say that principal overlaps
and both projections of product charts preserve the centers. -/
structure Compatible (F : Coordinates π) : Prop where
  special : ∀ u p, F u = some p → algebraMap R u.C π ∈ p.asIdeal
  cover : ∀ (I : Ideal R) (fg : I.FG) (adm : ∃ n : ℕ, π ^ n ∈ I),
    ∃ d : R, ∃ hd : d ∈ I, (F ⟨I, fg, adm, d, hd⟩).isSome
  changeChart : ∀ u v : Index π, u.I = v.I → ∀ p, F u = some p → ∀ z : u.C,
    algebraMap R u.C u.d * z = algebraMap R u.C v.d → z ∉ p.asIdeal → (F v).isSome
  product : ∀ u v : Index π, ∀ p q, F u = some p → F v = some q →
    ∃ r, F (u.prod v) = some r ∧
      (∀ φ : u.C →ₐ[R] (u.prod v).C, PrimeSpectrum.comap φ.toRingHom r = p) ∧
      (∀ ψ : v.C →ₐ[R] (u.prod v).C, PrimeSpectrum.comap ψ.toRingHom r = q)

def centers (π : R) (x : spa R) : Coordinates π :=
  fun u ↦ if h : x ∈ u.U then some (point u.mem ⟨x, h⟩) else none

theorem centers_active (x : spa R) (u : Index π) :
    (centers π x u).isSome ↔ x ∈ u.U := by
  unfold centers
  split <;> simp [*]

theorem centers_eq (x : spa R) (u : Index π) (p : u.Spec) :
    centers π x u = some p ↔ ∃ h : x ∈ u.U, point u.mem ⟨x, h⟩ = p := by
  unfold centers
  split <;> simp [*]

theorem centers_fiber (x : spa R) (u : Index π) (p : u.Spec) :
    centers π x u = some p ↔ x ∈ u.fiber p := by
  rw [centers_eq]
  exact ⟨fun ⟨h, e⟩ ↦ ⟨⟨x, h⟩, e, rfl⟩, by rintro ⟨⟨_, h⟩, e, rfl⟩; exact ⟨h, e⟩⟩

theorem change_iff (u v : Index π) (hi : u.I = v.I) {x : spa R} (hu : x ∈ u.U)
    (z : u.C) (h : algebraMap R u.C u.d * z = algebraMap R u.C v.d) :
    x ∈ v.U ↔ z ∉ (point u.mem ⟨x, hu⟩).asIdeal := by
  have he : algebraMap R (Localization.Away u.d) u.d ^ 1 * z.val =
      algebraMap R _ v.d := by rw [pow_one]; exact congrArg Subtype.val h
  rw [mem_point_iff u.mem _ z he, pow_one, not_lt]
  constructor
  · intro hv
    exact hv.2 _ (hi ▸ u.mem)
  intro hle
  exact ⟨ne_of_gt ((pos_iff_ne_zero.mpr hu.1).trans_le hle),
    fun _ ha ↦ (hu.2 _ (hi.symm ▸ ha)).trans hle⟩

theorem compatible_centers (hπ : IsPseudoUniformizer (π : B)) (x : spa R) :
    Compatible (centers π x) := by
  constructor
  · intro u p hp
    obtain ⟨h, rfl⟩ := (centers_eq ..).mp hp
    exact special _ _ hπ.isTopologicallyNilpotent
  · intro I fg adm
    obtain ⟨ι, _, f, e⟩ := asGenerators fg
    subst I
    obtain ⟨n, hn⟩ := adm
    have : Nonempty ι := by
      by_contra! hi
      have he : ideal f = ⊥ := by simp [ideal]
      rw [he, Ideal.mem_bot] at hn
      have hv := ((hπ.isUnit.pow n).map x.val.valuation).ne_zero
      exact hv (by rw [← Subring.coe_pow, hn, Subring.coe_zero, map_zero])
    obtain ⟨i, hi⟩ := Center.cover f hπ.isUnit ⟨n, hn⟩ x
    exact ⟨f i, Ideal.subset_span ⟨i, rfl⟩, (centers_active ..).mpr hi⟩
  · intro u v hi p hp z hz hn
    obtain ⟨h, rfl⟩ := (centers_eq ..).mp hp
    exact (centers_active ..).mpr ((change_iff u v hi h z hz).mpr hn)
  intro u v p q hp hq
  obtain ⟨hu, rfl⟩ := (centers_eq ..).mp hp
  obtain ⟨hv, rfl⟩ := (centers_eq ..).mp hq
  have hw : x ∈ (u.prod v).U := by rw [Index.U_prod]; exact ⟨hu, hv⟩
  exact ⟨_, (centers_eq ..).mpr ⟨hw, rfl⟩,
    fun φ ↦ compatible _ _ φ hu hw, fun ψ ↦ compatible _ _ ψ hv hw⟩

/-- Compactness in the constructible topology, expressed in terms of
pro-constructible sets in the original spectral topology. -/
theorem pro_nonempty {X : Type*} [TopologicalSpace X] [SpectralSpace X] {ι : Type*}
    [Nonempty ι] (U : ι → Set X) (hd : Directed (· ⊇ ·) U)
    (hn : ∀ i, (U i).Nonempty) (hc : ∀ i, IsProConstructible (U i)) :
    (⋂ i, U i).Nonempty := by
  have h : ∀ i, IsClosed[constructibleTopology X] (U i) :=
    fun i ↦ isProConstructible_iff_isClosed.mp (hc i)
  have ht := TauCeti.compactSpace_constructibleTopology X
  exact @IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed X
    (constructibleTopology X) ι _ U hd hn
    (fun i ↦ @IsClosed.isCompact _ (constructibleTopology X) _ ht (h i)) h

namespace Compatible

variable {F : Coordinates π}

/-- Once a center is prescribed in one chart at each stage, the principal
overlap condition determines precisely which other charts contain it. -/
theorem eq_centers (h : Compatible F) {x : spa R}
    (hx : ∀ u p, F u = some p → centers π x u = some p) : centers π x = F := by
  funext u
  cases e : F u with
  | some p => exact hx u p e
  | none =>
    have hn : x ∉ u.U := by
      intro hu
      obtain ⟨d, hd, ha⟩ := h.cover u.I u.fg u.adm
      let v : Index π := ⟨u.I, u.fg, u.adm, d, hd⟩
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (show (F v).isSome from ha)
      obtain ⟨hv, rfl⟩ := (centers_eq ..).mp (hx v p hp)
      obtain ⟨z, hz⟩ := divides v.mem (show u.d ∈ v.I from u.mem)
      have hh := h.changeChart v u rfl _ hp z hz.symm
        ((change_iff v u rfl hv z hz.symm).mp hu)
      simp [e] at hh
    simp [centers, hn]

private abbrev Active (F : Coordinates π) := Σ u : Index π, {p : u.Spec // F u = some p}

private def fibers (F : Coordinates π) (i : Active F) := i.1.fiber i.2.val

private theorem directed (h : Compatible F) : Directed (· ⊇ ·) (fibers F) := by
  rintro ⟨u, p, hp⟩ ⟨v, q, hq⟩
  obtain ⟨r, hr, hl, ht⟩ := h.product u v p q hp hq
  obtain ⟨φ⟩ := u.left_map v
  obtain ⟨ψ⟩ := u.right_map v
  refine ⟨⟨u.prod v, r, hr⟩, ?_, ?_⟩
  · intro x hx
    obtain ⟨hw, rfl⟩ := (centers_eq ..).mp ((centers_fiber x (u.prod v) r).mpr hx)
    have hu : x ∈ u.U := ((u.U_prod v) ▸ hw : x ∈ u.U ∩ v.U).1
    exact (centers_fiber ..).mp ((centers_eq ..).mpr
      ⟨hu, (compatible _ _ φ hu hw).symm.trans (hl φ)⟩)
  intro x hx
  obtain ⟨hw, rfl⟩ := (centers_eq ..).mp ((centers_fiber x (u.prod v) r).mpr hx)
  have hv : x ∈ v.U := ((u.U_prod v) ▸ hw : x ∈ u.U ∩ v.U).2
  exact (centers_fiber ..).mp ((centers_eq ..).mpr
    ⟨hv, (compatible _ _ ψ hv hw).symm.trans (ht ψ)⟩)

variable [IsTopologicalRing B] [IsTateRing B]

theorem exists_centers (h : Compatible F) (hR : IsOpen (R : Set B))
    (hπ : IsPseudoUniformizer (π : B)) : ∃ x : spa R, centers π x = F := by
  have : Nonempty (Active F) := by
    obtain ⟨d, hd, hs⟩ := h.cover ⊤ (Ideal.fg_top _) ⟨0, Submodule.mem_top⟩
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hs
    exact ⟨⟨_, p, hp⟩⟩
  have hn (i : Active F) : (fibers F i).Nonempty := by
    obtain ⟨u, p, hp⟩ := i
    obtain ⟨x, e⟩ := point_surjective u.mem hR hπ u.adm p (h.special _ _ hp)
    exact ⟨x.val, x, e, rfl⟩
  obtain ⟨x, hx⟩ := pro_nonempty (fibers F) h.directed hn
    (fun i ↦ i.1.closed_fiber hπ.isUnit i.2.val)
  exact ⟨x, h.eq_centers fun u p hp ↦ (centers_fiber ..).mpr
    (Set.mem_iInter.mp hx ⟨u, p, hp⟩)⟩

end Compatible

section Uniqueness

variable [IsTopologicalRing B] [IsTateRing B]

omit [IsTateRing B] in
theorem rational_index (hR : IsOpen (R : Set B)) (hπ : IsPseudoUniformizer (π : B))
    {W : Set (spa R)} (hW : W ∈ spaRationalFamily R) :
    ∃ u : Index π, W = u.U := by
  obtain ⟨T, s, hT, rfl⟩ := mem_spaRationalFamily_iff.mp hW
  obtain ⟨n, f, i, hf, he⟩ := rational_eq_domain hR hπ T s hT
  exact ⟨⟨ideal f, Submodule.fg_span (Set.finite_range f), hf, f i,
    Ideal.subset_span ⟨i, rfl⟩⟩, he⟩

theorem centers_injective (hR : IsOpen (R : Set B)) (hπ : IsPseudoUniformizer (π : B)) :
    Function.Injective (centers π) := by
  intro x y he
  apply Inseparable.eq
  rw [(isTopologicalBasis_spaRationalFamily R).inseparable_iff]
  intro W hW
  obtain ⟨u, rfl⟩ := rational_index hR hπ hW
  rw [← centers_active, ← centers_active, he]

theorem Compatible.unique (hR : IsOpen (R : Set B)) (hπ : IsPseudoUniformizer (π : B))
    {F : Coordinates π} (h : Compatible F) : ∃! x : spa R, centers π x = F := by
  obtain ⟨x, hx⟩ := h.exists_centers hR hπ
  exact ⟨x, hx, fun y hy ↦ centers_injective hR hπ (hy.trans hx.symm)⟩

end Uniqueness

/-- Inverse limit of the special fibres, described in affine coordinates.
Its topology is generated by the principal opens in the individual charts. -/
@[ext] structure Limit (π : R) where
  coord : Coordinates π
  compat : Compatible coord

namespace Limit

def principal (u : Index π) (z : u.C) : Set (Limit π) :=
  {y | ∃ p, y.coord u = some p ∧ z ∉ p.asIdeal}

instance : TopologicalSpace (Limit π) :=
  TopologicalSpace.generateFrom {V | ∃ u z, V = principal u z}

omit [TopologicalSpace B] in
theorem open_principal (u : Index π) (z : u.C) : IsOpen (principal u z) :=
  TopologicalSpace.GenerateOpen.basic _ ⟨u, z, rfl⟩

omit [TopologicalSpace B] in
theorem mem_principal_one (u : Index π) (y : Limit π) :
    y ∈ principal u 1 ↔ (y.coord u).isSome := by
  rw [Option.isSome_iff_exists]
  exact ⟨fun ⟨p, hp, _⟩ ↦ ⟨p, hp⟩, fun ⟨p, hp⟩ ↦
    ⟨p, hp, (Ideal.ne_top_iff_one _).mp p.isPrime.ne_top⟩⟩

end Limit

def toLimit (hπ : IsPseudoUniformizer (π : B)) (x : spa R) : Limit π :=
  ⟨centers π x, compatible_centers hπ x⟩

theorem continuous_toLimit (hπ : IsPseudoUniformizer (π : B)) :
    Continuous (toLimit hπ) := by
  rw [continuous_generateFrom_iff]
  rintro _ ⟨u, z, rfl⟩
  have he : toLimit hπ ⁻¹' Limit.principal u z =
      Subtype.val '' (point u.mem ⁻¹' (PrimeSpectrum.basicOpen z : Set _)) := by
    ext x
    change (∃ p, centers π x u = some p ∧ _) ↔ _
    constructor
    · rintro ⟨p, hp, hz⟩
      obtain ⟨h, rfl⟩ := (centers_eq ..).mp hp
      exact ⟨⟨x, h⟩, (PrimeSpectrum.mem_basicOpen ..).mpr hz, rfl⟩
    rintro ⟨⟨_, h⟩, hz, rfl⟩
    exact ⟨_, (centers_eq ..).mpr ⟨h, rfl⟩, (PrimeSpectrum.mem_basicOpen ..).mp hz⟩
  rw [he]
  exact u.open_U.isOpenMap_subtypeVal _ ((PrimeSpectrum.basicOpen z).isOpen.preimage
    (continuous_point u.mem))

variable [IsTopologicalRing B] [IsTateRing B]

theorem toLimit_bijective (hR : IsOpen (R : Set B)) (hπ : IsPseudoUniformizer (π : B)) :
    Function.Bijective (toLimit hπ) := by
  refine ⟨fun _ _ he ↦ centers_injective hR hπ (congrArg Limit.coord he), fun z ↦ ?_⟩
  obtain ⟨x, hx⟩ := z.compat.exists_centers hR hπ
  exact ⟨x, Limit.ext hx⟩

/-- The adic spectrum is homeomorphic to the compatible families of
special-fibre centers with the topology generated by chart opens. -/
def limitHomeomorph (hR : IsOpen (R : Set B)) (hπ : IsPseudoUniformizer (π : B)) :
    spa R ≃ₜ Limit π where
  toEquiv := Equiv.ofBijective _ (toLimit_bijective hR hπ)
  continuous_toFun := continuous_toLimit hπ
  continuous_invFun := by
    let e := Equiv.ofBijective _ (toLimit_bijective hR hπ)
    change Continuous e.symm
    rw [(isTopologicalBasis_spaRationalFamily R).continuous_iff]
    intro W hW
    obtain ⟨u, rfl⟩ := rational_index hR hπ hW
    have he : e.symm ⁻¹' u.U = Limit.principal u 1 := by
      ext y
      rw [Set.mem_preimage, ← centers_active, Limit.mem_principal_one]
      change ((e (e.symm y)).coord u).isSome = true ↔ _
      rw [e.apply_symm_apply]
    rw [he]
    exact Limit.open_principal ..

omit [IsTopologicalRing B] [IsTateRing B] in
/-- Every principal open on a chart pulls back to one chart domain.
If the section is `a/dⁿ`, use `da` in the ideal `I * Iⁿ`. -/
theorem principal_domain (hπ : IsPseudoUniformizer (π : B)) (u : Index π) (z : u.C) :
    ∃ v : Index π, toLimit hπ ⁻¹' Limit.principal u z = v.U := by
  obtain ⟨n, a, ha, he⟩ := (Ideal.mem_affineBlowup_iff u.mem).mp z.property
  obtain ⟨m, hm⟩ := u.adm
  let v : Index π := ⟨u.I ^ n, u.fg.pow, ⟨m * n, by rw [pow_mul]; exact Ideal.pow_mem_pow hm n⟩,
    a, ha⟩
  refine ⟨u.prod v, ?_⟩
  rw [Index.U_prod]
  ext x
  change (∃ p, centers π x u = some p ∧ z ∉ p.asIdeal) ↔ x ∈ u.U ∩ v.U
  constructor
  · rintro ⟨p, hp, hz⟩
    obtain ⟨h, rfl⟩ := (centers_eq ..).mp hp
    rw [mem_point_iff u.mem _ z he, not_lt] at hz
    refine ⟨h, ne_of_gt ((pow_pos (pos_iff_ne_zero.mpr h.1) n).trans_le hz), fun y hy ↦ ?_⟩
    obtain ⟨w, hw⟩ := u.fraction_exists (n := n) hy
    let t : u.U := ⟨x, h⟩
    have he' := value_eq (I := u.I) (d := u.d) t (n := n) (a := y) (z := w.val)
      (congrArg Subtype.val hw)
    change t.val.val.valuation y ≤ _
    rw [← he']
    exact (mul_le_mul' le_rfl (value_le_one u.mem t w)).trans (by rw [mul_one]; exact hz)
  rintro ⟨hu, hv⟩
  refine ⟨_, (centers_eq ..).mpr ⟨hu, rfl⟩, ?_⟩
  rw [mem_point_iff u.mem _ z he, not_lt]
  have h := hv.2 (u.d ^ n) (Ideal.pow_mem_pow u.mem n)
  rwa [Subring.coe_pow, map_pow] at h

/-- An open at the adic limit given by chart opens on a fixed ideal. -/
def OnStage (I : Ideal R) (W : Set (spa R)) :=
  ∀ x ∈ W, ∃ d ∈ I, x ∈ domain I d ∧ domain I d ⊆ W

omit [IsTopologicalRing B] [IsTateRing B] in
private theorem domain_cover (hπ : IsUnit (π : B)) (v : Index π) (x : spa R) :
    ∃ e ∈ v.I, x ∈ domain v.I e := by
  obtain ⟨ι, _, f, he⟩ := asGenerators v.fg
  obtain ⟨n, hn⟩ := v.adm
  rw [← he] at hn ⊢
  have : Nonempty ι := by
    by_contra! hi
    have e : ideal f = ⊥ := by simp [ideal]
    rw [e, Ideal.mem_bot] at hn
    exact ((hπ.pow n).map x.val.valuation).ne_zero
      (by rw [← Subring.coe_pow, hn, Subring.coe_zero, map_zero])
  obtain ⟨i, hi⟩ := cover f hπ ⟨n, hn⟩ x
  exact ⟨_, Ideal.subset_span ⟨i, rfl⟩, hi⟩

omit [IsTopologicalRing B] [IsTateRing B] in
theorem OnStage.multiply (hπ : IsUnit (π : B)) {W : Set (spa R)}
    (h : OnStage I W) (v : Index π) : OnStage (I * v.I) W := by
  intro x hx
  obtain ⟨d, hd, hx, hw⟩ := h x hx
  obtain ⟨e, he, hy⟩ := domain_cover hπ v x
  refine ⟨d * e, Ideal.mul_mem_mul hd he, ?_⟩
  rw [domain_mul hd he]
  exact ⟨⟨hx, hy⟩, Set.inter_subset_left.trans hw⟩

omit [IsTopologicalRing B] [IsTateRing B] in
theorem OnStage.union {W V : Set (spa R)} (h : OnStage I W) (h' : OnStage I V) :
    OnStage I (W ∪ V) := by
  rintro x (hx | hx)
  · obtain ⟨d, hd, hx, hw⟩ := h x hx
    exact ⟨d, hd, hx, hw.trans Set.subset_union_left⟩
  obtain ⟨d, hd, hx, hw⟩ := h' x hx
  exact ⟨d, hd, hx, hw.trans Set.subset_union_right⟩

/-- Every quasi-compact open descends to a union of affine charts on
one admissible blowup. -/
theorem compact_open_stage (hR : IsOpen (R : Set B)) (hπ : IsPseudoUniformizer (π : B))
    {W : Set (spa R)} (ho : IsOpen W) (hc : IsCompact W) :
    ∃ v : Index π, OnStage v.I W := by
  let T := {i : Index π | i.U ⊆ W}
  have hcov : W ⊆ ⋃ i : T, i.val.U := by
    intro x hx
    obtain ⟨V, hV, hx, hsub⟩ :=
      (isTopologicalBasis_spaRationalFamily R).exists_subset_of_mem_open hx ho
    obtain ⟨u, rfl⟩ := rational_index hR hπ hV
    exact Set.mem_iUnion.mpr ⟨⟨u, hsub⟩, hx⟩
  obtain ⟨s, hs⟩ := hc.elim_finite_subcover _ (fun i ↦ i.val.open_U) hcov
  have eq : W = ⋃ i ∈ s, (i : T).val.U :=
    Set.Subset.antisymm hs (Set.iUnion₂_subset fun i _ ↦ i.property)
  rw [eq]
  clear eq hs
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨⟨⊤, Ideal.fg_top _, ⟨0, Submodule.mem_top⟩, 1, Submodule.mem_top⟩, ?_⟩
    simp [OnStage]
  | @insert i s _ ih =>
    obtain ⟨u, hu⟩ := ih
    rw [Finset.set_biUnion_insert]
    have hi : OnStage i.val.I i.val.U := fun _ hx ↦
      ⟨i.val.d, i.val.mem, hx, Set.Subset.refl _⟩
    refine ⟨u.prod i.val, OnStage.union ?_ (hu.multiply hπ.isUnit i.val)⟩
    change OnStage (u.I * i.val.I) _
    rw [mul_comm]
    exact hi.multiply hπ.isUnit u

/-- One product refinement of any starting stage handles every member of
a finite family of quasi-compact opens at once. -/
theorem simultaneous_stage (hR : IsOpen (R : Set B)) (hπ : IsPseudoUniformizer (π : B))
    {ι : Type*} [Fintype ι] (W : ι → Set (spa R)) (ho : ∀ i, IsOpen (W i))
    (hc : ∀ i, IsCompact (W i)) (u : Index π) :
    ∃ v : Index π, ∀ i, OnStage (u.I * v.I) (W i) := by
  suffices hs : ∀ s : Finset ι, ∃ v : Index π, ∀ i ∈ s, OnStage v.I (W i) by
    obtain ⟨v, hv⟩ := hs Finset.univ
    exact ⟨v, fun i ↦ by rw [mul_comm]; exact (hv i (Finset.mem_univ i)).multiply hπ.isUnit u⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨u, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨v, hv⟩ := ih
    obtain ⟨w, hw⟩ := compact_open_stage hR hπ (ho i) (hc i)
    refine ⟨v.prod w, fun j hj ↦ ?_⟩
    change OnStage (v.I * w.I) _
    rcases Finset.mem_insert.mp hj with rfl | h
    · rw [mul_comm]
      exact hw.multiply hπ.isUnit v
    exact (hv j h).multiply hπ.isUnit w

/-- Cofinality of finite admissible chart covers among all open covers.
After descending a finite cover to one stage, take finitely many chart
denominators covering the spectrum and adjoin a strictly smaller power of
the pseudouniformizer. This makes the list admissible without introducing
any new nonempty chart. -/
theorem standard_refinement (hR : IsOpen (R : Set B)) (hπ : IsPseudoUniformizer (π : B))
    {ι : Type*} [Nonempty ι] (V : ι → Set (spa R)) (ho : ∀ i, IsOpen (V i))
    (hcov : ⋃ i, V i = Set.univ) :
    ∃ (n : ℕ) (_ : Nonempty (Fin n)) (g : Fin n → R), Admissible g π ∧
      ∀ i, ∃ j, domain (ideal g) (g i) ⊆ V j := by
  obtain ⟨W, hW, hfin, href, hw⟩ := exists_finite_spaRationalFamily_refinement
    (univ_mem_spaRationalFamily R) V ho hcov.ge
  let := hfin.fintype
  let one : Index π := ⟨⊤, Ideal.fg_top _, ⟨0, Submodule.mem_top⟩, 1, Submodule.mem_top⟩
  obtain ⟨v, hv⟩ := simultaneous_stage hR hπ (fun w : W ↦ w.val)
    (fun w ↦ (isTopologicalBasis_spaRationalFamily R).isOpen (hW w.property))
    (fun w ↦ isCompact_of_mem_spaRationalFamily (hW w.property)) one
  let u := one.prod v
  let D := {d : R | d ∈ u.I ∧ ∃ j, domain u.I d ⊆ V j}
  have hc : Set.univ ⊆ ⋃ d : D, domain u.I d.val := by
    intro x hx
    obtain ⟨w, hw', hxw⟩ := Set.mem_sUnion.mp (hw hx)
    obtain ⟨d, hd, hx, hs⟩ := hv ⟨w, hw'⟩ x hxw
    obtain ⟨j, hj⟩ := href w hw'
    exact Set.mem_iUnion.mpr ⟨⟨d, hd, j, hs.trans hj⟩, hx⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover _
    (fun d : D ↦ (Index.open_U (π := π) ⟨u.I, u.fg, u.adm, d.val, d.property.1⟩)) hc
  obtain ⟨m, hm⟩ := u.adm
  let e := Fintype.equivFin (Option s)
  let g : Fin (Fintype.card (Option s)) → R :=
    fun i ↦ (e.symm i).elim (π ^ (m + 1)) (fun d ↦ d.val.val)
  have hg (d : s) : g (e (some d)) = d.val.val := by simp [g]
  refine ⟨_, ⟨e none⟩, g, ⟨m + 1, Ideal.subset_span ⟨e none, by simp [g]⟩⟩, ?_⟩
  have hmax (i) (x : spa R) (hx : x ∈ domain (ideal g) (g i)) :
      x ∈ domain u.I (g i) := by
    obtain ⟨d, hd, hxd⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    exact ⟨hx.1, fun a ha ↦ (hxd.2 a ha).trans
      (hx.2 _ (Ideal.subset_span ⟨_, hg ⟨d, hd⟩⟩))⟩
  intro i
  obtain ⟨_ | d, rfl⟩ := e.surjective i
  · obtain ⟨j⟩ := ‹Nonempty ι›
    refine ⟨j, fun x hx ↦ ?_⟩
    have hl := (hmax _ x hx).2 _ hm
    have he : g (e none) = π ^ (m + 1) := by simp [g]
    rw [he, pow_succ, Subring.coe_mul, map_mul] at hl
    have hp : x.val.valuation (π ^ m : R) ≠ 0 := by
      rw [Subring.coe_pow]
      exact ((hπ.isUnit.pow m).map x.val.valuation).ne_zero
    have hlt := Valuation.IsContinuous.lt_one_of_isTopologicallyNilpotent
      ((isContinuous_def _).mp ((mem_spa_iff _ _).mp x.property).1) hπ.isTopologicallyNilpotent
    exact absurd hl (mul_lt_of_lt_one_right (pos_iff_ne_zero.mpr hp) hlt).not_ge
  obtain ⟨j, hj⟩ := d.val.property.2
  refine ⟨j, fun x hx ↦ hj ?_⟩
  simpa only [hg] using hmax _ x hx

/-- The refining list can always be taken to be a full product with a
prescribed admissible list, as required by the cohomology transition maps. -/
theorem product_refinement (hR : IsOpen (R : Set B)) (hπ : IsPseudoUniformizer (π : B))
    {ι : Type*} [Nonempty ι] (V : ι → Set (spa R)) (ho : ∀ i, IsOpen (V i))
    (hcov : ⋃ i, V i = Set.univ) {α : Type*} (f : α → R) (hf : Admissible f π) :
    ∃ (n : ℕ) (_ : Nonempty (Fin n)) (g : Fin n → R), Admissible g π ∧
      Admissible (combine f g) π ∧
      ∀ i, ∃ j, domain (ideal (combine f g)) (combine f g i) ⊆ V j := by
  obtain ⟨n, hn, g, hg, he⟩ := standard_refinement hR hπ V ho hcov
  refine ⟨n, hn, g, hg, admissible_product _ _ hf hg, ?_⟩
  rintro ⟨i, k⟩
  obtain ⟨j, hj⟩ := he k
  refine ⟨j, ?_⟩
  change domain _ (f i * g k) ⊆ _
  rw [show ideal (combine f g) = ideal f * ideal g from span_combine f g,
    domain_mul (show f i ∈ ideal f from Ideal.subset_span ⟨i, rfl⟩)
      (show g k ∈ ideal g from Ideal.subset_span ⟨k, rfl⟩)]
  exact Set.inter_subset_right.trans hj

end ScottishThirtyNine.Charts.Center
end
