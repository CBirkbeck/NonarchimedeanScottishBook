module

public import Mathlib.RingTheory.MvPowerSeries.Expand

public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Distinguished
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Weierstrass.Quotient
public import TauCeti.RingTheory.Huber.Restricted.Gauss.Norm
public import TauCeti.RingTheory.Huber.Restricted.OneVariable

/-!
# Weierstrass reduction over a complete ultrametric coefficient ring

The coefficient ring can have nilpotents and its norm need not be
multiplicative. We assume a trivially valued field of constants. A restricted
series reducing to a nonzero polynomial over these constants becomes
multiplicatively distinguished after a triangular substitution. The quotient
is finite over a restricted series ring in one fewer variable.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty.Weierstrass

open TauCeti TauCeti.MvPowerSeries MvPowerSeries IsUltrametricDist

variable {R k σ : Type*} [NormedCommRing R] [IsUltrametricDist R] [Field k]
  {φ : k →+* R}

local notation "Tate" => IsRestricted.subring (R := R) (fun _ : σ ↦ 1)
local notation "Extra" => IsRestricted.subring (R := R) (fun _ : Option σ ↦ 1)

/-- A coefficient reducing to a scalar from the trivially valued field
lies in the closed unit ball. -/
theorem coeff_le (hφ : ∀ a ≠ 0, ‖φ a‖ = 1) {x : R}
    (h : ∃ a : k, ‖x - φ a‖ < 1) : ‖x‖ ≤ 1 := by
  obtain ⟨a, ha⟩ := h
  have hb : ‖φ a‖ ≤ 1 := by
    by_cases hz : a = 0
    · simp [hz]
    exact (hφ a hz).le
  simpa only [sub_add_cancel] using
    (norm_add_le_max (x - φ a) (φ a)).trans (max_le ha.le hb)

/-- The preimage of the field of constants under reduction modulo the
open unit ball. -/
def scalarModel (hφ : ∀ a ≠ 0, ‖φ a‖ = 1) : Subring R where
  carrier := {x | ∃ a : k, ‖x - φ a‖ < 1}
  zero_mem' := ⟨0, by simp⟩
  one_mem' := ⟨1, by simp⟩
  neg_mem' := by
    rintro x ⟨a, ha⟩
    exact ⟨-a, by rwa [map_neg, neg_sub_neg, norm_sub_rev]⟩
  add_mem' := by
    rintro x y ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a + b, ?_⟩
    rw [map_add, add_sub_add_comm]
    exact (norm_add_le_max _ _).trans_lt (max_lt ha hb)
  mul_mem' := by
    rintro x y ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a * b, ?_⟩
    rw [map_mul, ← sub_add_sub_cancel (x * y) (x * φ b) (φ a * φ b), ← mul_sub, ← sub_mul]
    have hx := coeff_le hφ (x := x) ⟨a, ha⟩
    have hy := coeff_le hφ (x := φ b) ⟨b, by simp⟩
    exact (norm_add_le_max _ _).trans_lt (max_lt
      ((norm_mul_le _ _).trans_lt ((mul_le_of_le_one_left (norm_nonneg _) hx).trans_lt hb))
      ((norm_mul_le _ _).trans_lt ((mul_le_of_le_one_right (norm_nonneg _) hy).trans_lt ha)))

/-- Every scalar of norm one is a unit whose multiplication preserves norm.
This persists under perturbations of norm strictly smaller than one. -/
theorem model_unit [CompleteSpace R] (hφ : ∀ a ≠ 0, ‖φ a‖ = 1)
    {x : R} (hx : x ∈ scalarModel hφ) (hn : ‖x‖ = 1) : IsNormMulUnit x := by
  obtain ⟨a, ha⟩ := hx
  have hz : a ≠ 0 := by
    intro e
    simp [e, hn] at ha
  let u : Rˣ := Units.map φ.toMonoidHom (Units.mk0 a hz)
  have hu : IsNormMulUnit (φ a) := by
    change IsNormMulUnit (u : R)
    rw [u.isNormMulUnit_iff_norm_inv]
    change ‖φ a⁻¹‖ = ‖φ a‖⁻¹
    rw [hφ _ (inv_ne_zero hz), hφ _ hz, inv_one]
  exact hu.of_norm_sub_lt (by rwa [hφ _ hz])

/-- Triangular substitutions preserve coefficient subrings. The coefficient
formula is a finite sum, so no completeness of the subring is needed. -/
theorem coeff_triangular [Finite σ] [NormOneClass R] (S : Subring R) (f : Extra)
    (hf : ∀ i, coeff i f.val ∈ S) (α : σ → ℕ) (hα : ∀ i, α i ≠ 0)
    (i : Option σ →₀ ℕ) :
    coeff i (restrictedTriangularEquiv α hα f).val ∈ S := by
  have ht := hasSubst_coe (constantCoeff_triangularFamily hα (1 : R))
  rw [coe_restrictedTriangularEquiv, coeff_subst ht, finsum_eq_sum _
    (coeff_subst_finite ht f.val i)]
  refine S.sum_mem fun j _ ↦ S.mul_mem (hf j) ?_
  rw [← MvPolynomial.coe_finsuppProd_pow, MvPolynomial.coeff_coe]
  have hm (x : Option σ) : MvPolynomial.map S.subtype (triangularFamily α (1 : S) x) =
      triangularFamily α (1 : R) x := by
    cases x <;> simp
  have he : MvPolynomial.map S.subtype (j.prod fun x n ↦ triangularFamily α (1 : S) x ^ n) =
      (j.prod fun x n ↦ triangularFamily α (1 : R) x ^ n) := by
    simp only [Finsupp.prod, map_prod, map_pow, hm]
  rw [← he, MvPolynomial.coeff_map]
  exact Subtype.property _

/-- In the distinguished degree the original constant supplied by the
triangular substitution theorem may be unspecified. Its distance from
the actual constant coefficient is small, so it has scalar reduction too. -/
theorem constant_model (hφ : ∀ a ≠ 0, ‖φ a‖ = 1) {a : R} (f : Tate)
    (hc : coeff 0 f.val ∈ scalarModel hφ) (hd : ‖f - algebraMap R Tate a‖ < 1) :
    a ∈ scalarModel hφ := by
  have h := (norm_coeff_mul_prod_le (f - algebraMap R Tate a) 0).trans_lt hd
  have he : ‖coeff 0 f.val - a‖ < 1 := by simpa [coeff_C] using h
  obtain ⟨b, hb⟩ := hc
  refine ⟨b, ?_⟩
  rw [← sub_add_sub_cancel a (coeff 0 f.val) (φ b)]
  rw [norm_sub_rev] at he
  exact (norm_add_le_max _ _).trans_lt (max_lt he hb)

variable [CompleteSpace R]

/-- After a triangular substitution the distinguished coefficient is a
multiplicative unit over the restricted algebra in the other variables. -/
theorem distinguish [Finite σ] [NormOneClass R] (hφ : ∀ a ≠ 0, ‖φ a‖ = 1)
    (f : Extra) (hn : ‖f‖ = 1) (hc : ∀ d, coeff d f.val ∈ scalarModel hφ) :
    ∃ (α : σ → ℕ) (hα : ∀ i, α i ≠ 0) (s : ℕ),
      PowerSeries.IsMulDistinguished 1 s (restrictedOptionEquiv
        (restrictedTriangularEquiv α hα f) : PowerSeries Tate) := by
  obtain ⟨α, hα, s, a, ha, hd, he⟩ :=
    exists_restrictedTriangularEquiv_isDistinguished f
    (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero))
  rw [hn] at ha he
  have hmem : a ∈ scalarModel hφ := by
    refine constant_model hφ _ ?_ he
    rw [coeff_restrictedOptionEquiv (c := fun _ ↦ 1), coeff_coeff_optionEquivLeft]
    exact coeff_triangular _ f hc α hα _
  refine ⟨α, hα, s, hd, isNormMulUnit_of_norm_sub_C_lt (model_unit hφ hmem ha) ?_⟩
  rw [algebraMap_isRestrictedSubring_eq_mk_C] at he
  exact he.trans_eq ha.symm

section Transport

variable {A B C D : Type*} [CommRing A] [CommRing B] [CommRing C] [CommRing D]

/-- Transfer finiteness along coordinate changes and then pass to any
quotient in which the chosen distinguished element vanishes. -/
theorem transfer (u : A ≃+* B) (v : C ≃+* D) (f : C) (I : Ideal C)
    (hf : f ∈ I) (h : ∃ g : B →+* (D ⧸ Ideal.span {v f}), g.Finite) :
    ∃ h : A →+* (C ⧸ I), h.Finite := by
  obtain ⟨g, hg⟩ := h
  let w := Ideal.quotientEquiv (Ideal.span {f}) (Ideal.span {v f}) v (by
    rw [Ideal.map_span, Set.image_singleton]; rfl)
  have hle := (Ideal.span_singleton_le_iff_mem I).mpr hf
  have hu := RingHom.Finite.of_surjective u.toRingHom u.surjective
  have hw := RingHom.Finite.of_surjective w.symm.toRingHom w.symm.surjective
  have hi := RingHom.Finite.of_surjective (Ideal.Quotient.factor hle)
    (Ideal.Quotient.factor_surjective hle)
  exact ⟨_, hi.comp (hw.comp (hg.comp hu))⟩

theorem noetherian [IsNoetherianRing A] (h : ∃ f : A →+* B, f.Finite) :
    IsNoetherianRing B := by
  obtain ⟨f, hf⟩ := h
  let := f.toAlgebra
  have : Module.Finite A B := hf
  exact IsNoetherianRing.of_finite A B

theorem finite_algebra [Algebra A B] (h : Module.Finite A B) :
    ∃ f : A →+* B, f.Finite :=
  ⟨_, RingHom.finite_algebraMap.mpr h⟩

theorem finite_basis [Algebra A B] (h : PowerBasis A B) :
    ∃ f : A →+* B, f.Finite :=
  finite_algebra (.of_basis h.basis)

end Transport

/-- The one-variable Weierstrass quotient, in Tau Ceti's Huber model. -/
theorem noetherian_one [IsNoetherianRing R]
    {f : Huber.restrictedMvPowerSeriesSubring 1 R} {s : ℕ}
    (h : PowerSeries.IsMulDistinguished 1 s
      (Huber.restrictedMvPowerSeriesSubringOneEquiv f : PowerSeries R)) :
    IsNoetherianRing (↥(Huber.restrictedMvPowerSeriesSubring 1 R) ⧸ Ideal.span {f}) := by
  have hf := PowerSeries.IsMulDistinguished.finite_quotient
    (R := R) (c := 1) (s := s) (g := Huber.restrictedMvPowerSeriesSubringOneEquiv f) h zero_lt_one
  have hfin := finite_algebra hf
  apply noetherian (A := R)
  exact transfer (RingEquiv.refl R) (Huber.restrictedMvPowerSeriesSubringOneEquiv (R := R)) f
    (Ideal.span {f})
    (Ideal.subset_span (Set.mem_singleton _)) hfin

omit [CompleteSpace R] in
/-- A unit-radius series with all coefficients reducing to field elements
and a nonzero reduction has norm one. -/
theorem norm_one_of_scalar (hφ : ∀ a ≠ 0, ‖φ a‖ = 1) (f : Tate)
    (hc : ∀ i, coeff i f.val ∈ scalarModel hφ) (hu : ∃ i, ‖coeff i f.val‖ = 1) :
    ‖f‖ = 1 := by
  apply le_antisymm
  · apply MvPowerSeries.norm_le_iff.mpr
    intro i
    simpa using coeff_le hφ (x := coeff i f.val) (hc i)
  obtain ⟨i, hi⟩ := hu
  simpa [hi] using norm_coeff_mul_prod_le f i

/-- The algebraic Huber subring is identified with the Gauss model by
the identity on underlying power series. -/
def gauss (R : Type*) [NormedCommRing R] [IsUltrametricDist R] (n : ℕ) :
    Huber.restrictedMvPowerSeriesSubring n R ≃+*
      IsRestricted.subring (R := R) (fun _ : Fin n ↦ 1) :=
  RingEquiv.subringCongr (by
    ext f
    rw [Huber.mem_restrictedMvPowerSeriesSubring]
    exact Huber.isRestricted_iff_isRestricted_one)

omit [CompleteSpace R] in
theorem gauss_val (n : ℕ) (f : Huber.restrictedMvPowerSeriesSubring n R) :
    (gauss R n f).val = f.val := rfl

/-- Pass from a normalized element of a quotient ideal to a finite
map from the series ring in one fewer variable. -/
theorem finite_option [Finite σ] [NormOneClass R] (hφ : ∀ a ≠ 0, ‖φ a‖ = 1) (f : Extra)
    (hc : ∀ i, coeff i f.val ∈ scalarModel hφ) (hu : ∃ i, ‖coeff i f.val‖ = 1) :
    ∃ h : Tate →+* (↥Extra ⧸ Ideal.span {f}), h.Finite := by
  obtain ⟨α, hα, s, hd⟩ := distinguish hφ f (norm_one_of_scalar hφ f hc hu) hc
  let e := restrictedTriangularEquiv α hα (R := R)
  let : Algebra ↥Tate ↥Extra := instAlgebraIsRestrictedSubringOption (R := R)
    (c := fun _ : Option σ ↦ 1)
  have hf := finite_basis (restrictedOptionQuotientPowerBasis
    (c := fun _ : Option σ ↦ 1) (g := e f) (s := s) hd)
  exact transfer (RingEquiv.refl _) e.toRingEquiv f _
    (Ideal.subset_span (Set.mem_singleton _)) hf

open TauCeti.Huber (restrictedMvPowerSeriesSubring restrictedMvPowerSeriesCompletion)

variable {n : ℕ}

/-- Renumber the first variable as the separated variable. -/
def split (R : Type*) [NormedCommRing R] [IsUltrametricDist R] (n : ℕ) :
    restrictedMvPowerSeriesSubring (n + 1) R ≃+*
      IsRestricted.subring (R := R) (fun _ : Option (Fin n) ↦ 1) :=
  (gauss R (n + 1)).trans (IsRestricted.renameAlgEquiv (finSuccEquiv n) (fun _ ↦ 1)).toRingEquiv

omit [CompleteSpace R] in
theorem coeff_split (f : restrictedMvPowerSeriesSubring (n + 1) R)
    (i : Option (Fin n) →₀ ℕ) :
    coeff i (split R n f).val = coeff (i.equivMapDomain (finSuccEquiv n).symm) f.val :=
  IsRestricted.coeff_renameAlgEquiv (finSuccEquiv n) (fun _ ↦ 1) (gauss R (n + 1) f) i

/-- Finiteness over one fewer variable in the Huber restricted series ring.
The normalized element may be any member of the ideal. In particular the
argument applies to a normalized multiple of a power of a generator. -/
theorem finite (hφ : ∀ a ≠ 0, ‖φ a‖ = 1)
    (f : restrictedMvPowerSeriesSubring (n + 1) R)
    (hc : ∀ i, ∃ a : k, ‖coeff i f.val - φ a‖ < 1) (hu : ∃ i, ‖coeff i f.val‖ = 1)
    (I : Ideal ↥(restrictedMvPowerSeriesSubring (n + 1) R)) (hf : f ∈ I) :
    ∃ h : restrictedMvPowerSeriesSubring n R →+* (_ ⧸ I), h.Finite := by
  have : NormOneClass R := ⟨by simpa using hφ 1 one_ne_zero⟩
  apply transfer (gauss R n) (split R n) f I hf
  apply finite_option hφ
  · intro i
    rw [coeff_split]
    exact hc _
  obtain ⟨i, hi⟩ := hu
  refine ⟨i.equivMapDomain (finSuccEquiv n), ?_⟩
  simpa only [coeff_split, ← Finsupp.equivMapDomain_trans, Equiv.self_trans_symm,
    Finsupp.equivMapDomain_refl] using hi

theorem noetherian_quotient [IsNoetherianRing ↥(restrictedMvPowerSeriesSubring n R)]
    (hφ : ∀ a ≠ 0, ‖φ a‖ = 1) (f : restrictedMvPowerSeriesSubring (n + 1) R)
    (hc : ∀ i, ∃ a : k, ‖coeff i f.val - φ a‖ < 1) (hu : ∃ i, ‖coeff i f.val‖ = 1)
    (I : Ideal ↥(restrictedMvPowerSeriesSubring (n + 1) R)) (hf : f ∈ I) :
    IsNoetherianRing (_ ⧸ I) :=
  noetherian (finite hφ f hc hu I hf)

section Frobenius

variable (p : ℕ) [Fact p.Prime] [CharP R p]

omit [CompleteSpace R] in
/-- Taking the p-th power dilates the exponents and raises the
coefficients to their p-th powers. -/
theorem coeff_dilate (u : R) (g : restrictedMvPowerSeriesSubring n R)
    (d : Fin n →₀ ℕ) :
    coeff (p • d) (algebraMap R _ u * g ^ p : restrictedMvPowerSeriesSubring n R).val =
      u * (coeff d g.val) ^ p := by
  change coeff _ (C u * g.val ^ p) = _
  rw [coeff_C_mul, ← map_frobenius_expand p (Fact.out : p.Prime).ne_zero, coeff_map,
    coeff_expand_smul, frobenius_def]

omit [CompleteSpace R] in
theorem coeff_dilate_zero (u : R) (g : restrictedMvPowerSeriesSubring n R)
    (d : Fin n →₀ ℕ) {i : Fin n} (hi : ¬ p ∣ d i) :
    coeff d (algebraMap R _ u * g ^ p : restrictedMvPowerSeriesSubring n R).val = 0 := by
  change coeff _ (C u * g.val ^ p) = _
  rw [coeff_C_mul, ← map_frobenius_expand p (Fact.out : p.Prime).ne_zero, coeff_map,
    coeff_expand_of_not_dvd _ _ _ hi, map_zero, mul_zero]

/-- In characteristic p it suffices to normalize the p-th powers of the
individual coefficients. The multiplier need not be invertible. -/
theorem finite_of_pow (hφ : ∀ a ≠ 0, ‖φ a‖ = 1)
    (g : restrictedMvPowerSeriesSubring (n + 1) R) (u : R)
    (hc : ∀ i, ∃ a : k, ‖u * (coeff i g.val) ^ p - φ a‖ < 1)
    (hu : ∃ i, ‖u * (coeff i g.val) ^ p‖ = 1) :
    ∃ h : restrictedMvPowerSeriesSubring n R →+*
      (↥(restrictedMvPowerSeriesSubring (n + 1) R) ⧸ Ideal.span {g}), h.Finite := by
  apply finite hφ (algebraMap R _ u * g ^ p)
  · intro d
    by_cases hd : ∀ i, p ∣ d i
    · let m := d.mapRange (fun n ↦ n / p) (Nat.zero_div p)
      have he : p • m = d := (Finsupp.ext fun a ↦ Nat.eq_mul_of_div_eq_right (hd a) rfl).symm
      rw [← he, coeff_dilate]
      exact hc _
    obtain ⟨i, hi⟩ := not_forall.mp hd
    exact ⟨0, by rw [coeff_dilate_zero _ _ _ _ hi, map_zero, sub_zero,
                   norm_zero]; exact zero_lt_one⟩
  · obtain ⟨i, hi⟩ := hu
    exact ⟨p • i, by rwa [coeff_dilate]⟩
  · apply Ideal.mul_mem_left
    exact Ideal.pow_mem_of_mem _ (Ideal.subset_span (Set.mem_singleton _)) _
      (Fact.out : p.Prime).pos

theorem noetherian_of_pow [IsNoetherianRing ↥(restrictedMvPowerSeriesSubring n R)]
    (hφ : ∀ a ≠ 0, ‖φ a‖ = 1) (g : restrictedMvPowerSeriesSubring (n + 1) R) (u : R)
    (hc : ∀ i, ∃ a : k, ‖u * (coeff i g.val) ^ p - φ a‖ < 1)
    (hu : ∃ i, ‖u * (coeff i g.val) ^ p‖ = 1) :
    IsNoetherianRing (↥(restrictedMvPowerSeriesSubring (n + 1) R) ⧸ Ideal.span {g}) :=
  noetherian (finite_of_pow p hφ g u hc hu)

end Frobenius

end ScottishThirty.Weierstrass
end
