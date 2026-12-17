module
public import LocalPerfectoid.Questions.Q11.Clopen

/-! # Rationality of a clopen component over a rational domain

Approximate the idempotent by an algebraic fraction. On a classical
point of the rational domain the desired component is characterized
by the absolute value of the fraction being at least one.
-/

@[expose] public section
noncomputable section
namespace ScottishEleven.Refine

open TauCeti TauCeti.Huber

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {A : Type} [NormedCommRing A] [IsUltrametricDist A] [NormedAlgebra K A] [CompleteSpace A]
    {m : ℕ} {g : A} {f : Fin m → A}

section Algebraic
variable {R : Type} [CommRing R] [Algebra K R] {n : ℕ}

theorem indicator (hR : IsAffinoidAlgebra K R) (x : MaximalSpectrum R)
    {e z : R} (he : IsIdempotentElem e) (hz : pointNorm K x (e - z) < 1) :
    x ∈ MaximalSpectrum.basicOpen e ↔ 1 ≤ pointNorm K x z := by
  rw [MaximalSpectrum.mem_basicOpen]
  constructor
  · intro hn
    have h₀ : e - 1 ∈ x.asIdeal := (x.isMaximal.isPrime.mem_or_mem
      (show e * (e - 1) ∈ x.asIdeal by
        rw [mul_sub, he.eq, mul_one, sub_self]; exact x.asIdeal.zero_mem)).resolve_left hn
    have h₁ : pointNorm K x e = 1 := (pointNorm_eq_of_sub_mem h₀).trans pointNorm_one
    have ht := hR.pointNorm_add_le x (e - z) z
    rw [sub_add_cancel, h₁] at ht
    exact (le_max_iff.mp ht).resolve_left (not_le.mpr hz)
  intro hn hmem
  have h₀ := hR.pointNorm_eq_zero_iff.mpr hmem
  have ht := hR.pointNorm_add_le x (-(e - z)) e
  rw [neg_sub, sub_add_cancel, h₀, ← neg_sub, x.pointNorm_neg] at ht
  exact (not_le.mpr (max_lt hz zero_lt_one)) (hn.trans ht)

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem span_power {u : R} {v : Fin n → R}
    (h : Ideal.span (insert u (Set.range v)) = ⊤) (a : R) (k : ℕ) :
    Ideal.span (insert a (Set.range fun i : Fin (n + 1) ↦
    ((Fin.cons u v : Fin (n + 1) → R) i) ^ k)) = ⊤ := by
  by_contra hn
  obtain ⟨I, hI, hsub⟩ := Ideal.exists_le_maximal _ hn
  have hmem (i) : (Fin.cons u v : Fin (n + 1) → R) i ∈ I :=
    hI.isPrime.mem_of_pow_mem (n := k)
      (hsub (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_range_self i))))
  apply hI.ne_top
  refine top_unique ?_
  rw [← h, Ideal.span_le]
  rintro _ (rfl | ⟨i, rfl⟩)
  · exact hmem 0
  simpa using hmem i.succ

theorem threshold (hR : IsAffinoidAlgebra K R) {u : R} {v : Fin n → R}
    (h : Ideal.span (insert u (Set.range v)) = ⊤) (a : R) (k : ℕ) :
    IsRationalDomain K (rationalDomain K u v ∩
      {x : MaximalSpectrum R | pointNorm K x u ^ k ≤ pointNorm K x a}) := by
  let w := fun i : Fin (n + 1) ↦ ((Fin.cons u v : Fin (n + 1) → R) i) ^ k
  suffices rationalDomain K u v ∩ {x | pointNorm K x u ^ k ≤ pointNorm K x a} =
      rationalDomain K u v ∩ rationalDomain K a w by
    rw [this]
    exact IsRationalDomain.inter hR (isRationalDomain_rationalDomain h)
      (isRationalDomain_rationalDomain (span_power h a k))
  ext x
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_rationalDomain]
  refine and_congr_right fun hx ↦ ⟨fun ha ↦ ⟨?_, ?_⟩, fun hw ↦ ?_⟩
  · exact ((pow_pos ((pointNorm_nonneg _).lt_of_ne hx.1.symm) k).trans_le ha).ne'
  · intro i
    dsimp [w]
    rw [x.pointNorm_pow]
    refine (pow_le_pow_left₀ (pointNorm_nonneg _) ?_ k).trans ha
    cases i using Fin.cases with
    | zero => exact le_rfl
    | succ j => simpa using hx.2 j
  simpa [w, x.pointNorm_pow] using hw.2 0

end Algebraic

theorem fraction (hA : IsAffinoidAlgebra K A)
    (h : Ideal.span (insert g (Set.range f)) = ⊤) (e : RationalFraction g f) :
    ∃ (a : A) (k : ℕ) (z : RationalFraction g f),
      z * (algebraMap A _ g) ^ k = algebraMap A _ a ∧
      ∀ x : MaximalSpectrum (RationalFraction g f), pointNorm K x (e - z) < 1 := by
  let q := Ideal.Quotient.mkₐ K (rationalIdeal g f)
  let U := q '' Metric.ball 0 1
  have ho : IsOpen U := by
    have hop : IsOpenMap q := QuotientAddGroup.isOpenMap_coe
    exact hop _ Metric.isOpen_ball
  have hv := ho.preimage (continuous_const (y := e) |>.sub continuous_id)
  have he : e ∈ (fun x ↦ e - x) ⁻¹' U := by
    change e - e ∈ U
    rw [sub_self]
    exact ⟨0, Metric.mem_ball_self zero_lt_one, map_zero q⟩
  let ρ := IsLocalization.Away.lift (S := Localization.Away g) g
    (RationalFraction.isUnit_algebraMap h)
  obtain ⟨w, t, ht, het⟩ := (RationalFraction.denseRange_awayLift hA (Localization.Away g) h)
    |>.exists_mem_open hv ⟨e, he⟩
  obtain ⟨⟨a, _, k, rfl⟩, hw⟩ := IsLocalization.surj (Submonoid.powers g) w
  refine ⟨a, k, ρ w, ?_, fun x ↦ ?_⟩
  · have hh := congrArg ρ hw
    change ρ (w * algebraMap A _ (g ^ k)) = ρ (algebraMap A _ a) at hh
    rw [map_mul] at hh
    simpa only [ρ, IsLocalization.Away.lift_eq, map_pow] using hh
  change q t = e - ρ w at het
  rw [← het, ← IsAffinoidAlgebra.pointNorm_maximalSpectrumComap
    (RationalFraction.isAffinoidAlgebra hA g f) q]
  exact ((hA.isRestricted_subring (τ := Fin m)).pointNorm_le_norm _ t).trans_lt
    (by simpa [Metric.mem_ball] using ht)

theorem component (hA : IsAffinoidAlgebra K A)
    (h : Ideal.span (insert g (Set.range f)) = ⊤) (e : RationalFraction g f)
    (he : IsIdempotentElem e)
    (hc : (RationalFraction.isAffinoidAlgebra hA g f).maximalSpectrumComap
      (IsScalarTower.toAlgHom K A _) ⁻¹' U =
      (MaximalSpectrum.basicOpen e : Set (MaximalSpectrum (RationalFraction g f)))) :
    IsRationalDomain K (rationalDomain K g f ∩ U) := by
  let θ := IsScalarTower.toAlgHom K A (RationalFraction g f)
  let hD := RationalFraction.isAffinoidAlgebra hA g f
  obtain ⟨a, k, z, hz, hze⟩ := fraction hA h e
  suffices rationalDomain K g f ∩ U = rationalDomain K g f ∩
      {x | pointNorm K x g ^ k ≤ pointNorm K x a} by
    rw [this]
    exact threshold hA h a k
  ext x
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  refine and_congr_right fun hx ↦ ?_
  have hr : Set.range (hD.maximalSpectrumComap θ) = rationalDomain K g f :=
    (RationalFraction.isAffinoidSubdomainMap hA h).range_maximalSpectrumComap hA
  obtain ⟨y, rfl⟩ := hr.symm ▸ hx
  have hy : y ∈ hD.maximalSpectrumComap θ ⁻¹' U ↔ y ∈ MaximalSpectrum.basicOpen e := by
    rw [hc]
    rfl
  have hpos : 0 < pointNorm K y (θ g) :=
    (pointNorm_nonneg _).lt_of_ne
      (hD.isUnit_iff_forall_pointNorm_ne_zero.mp (RationalFraction.isUnit_algebraMap h) y).symm
  change y ∈ hD.maximalSpectrumComap θ ⁻¹' U ↔ _
  rw [hy, indicator hD y he (hze y), hD.pointNorm_maximalSpectrumComap,
    hD.pointNorm_maximalSpectrumComap]
  change z * θ g ^ k = θ a at hz
  rw [← hz, hD.pointNorm_mul, y.pointNorm_pow]
  exact (le_mul_iff_one_le_left (pow_pos hpos k)).symm

section Abstract

variable {R S : Type} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    {φ : R →ₐ[K] S} {V : Set (MaximalSpectrum R)}

/-- **Gerritzen–Grauert.** No reducedness, discreteness of the value
group or separability of the residue field is needed. -/
theorem gerritzen_grauert (hR : IsAffinoidAlgebra K R) (h : IsAffinoidSubdomainMap φ V) :
    ∃ (J : Type) (_ : Fintype J) (W : J → Set (MaximalSpectrum R)),
      (∀ j, IsRationalDomain K (W j)) ∧ V = ⋃ j, W j := by
  obtain ⟨J, _, W, hW, hcov, hs⟩ := local_surjective hR h
  let _ := hR.residueNormedCommRing
  let _ := hR.residueNormedAlgebra
  have := hR.isUltrametricDist_residueNormedCommRing
  have := hR.completeSpace_residueNormedCommRing
  refine ⟨J, inferInstance, fun j ↦ W j ∩ V, fun j ↦ ?_, ?_⟩
  · obtain ⟨m, g, f, hgf, hw⟩ := isRationalDomain_iff.mp (hW j)
    let θ := IsScalarTower.toAlgHom K R (RationalFraction g f)
    have hθ := RationalFraction.isAffinoidSubdomainMap hR hgf
    have hD := RationalFraction.isAffinoidAlgebra hR g f
    obtain ⟨L, _, _, u, hu⟩ := h.exists_preimage hR hD θ
    have hsub : Set.range (hD.maximalSpectrumComap θ) ⊆ W j := by
      rw [hw]
      exact hθ.range_maximalSpectrumComap_subset
    obtain ⟨e, he, hc⟩ := clopen hD hu (hs j _ L hD θ u hsub hu)
    change IsRationalDomain K (W j ∩ V)
    rw [hw]
    exact component hR hgf e he hc
  ext x
  rw [Set.mem_iUnion]
  refine ⟨fun hx ↦ ?_, fun ⟨j, hj⟩ ↦ hj.2⟩
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcov hx)
  exact ⟨j, hj, hx⟩

end Abstract
end ScottishEleven.Refine
end
