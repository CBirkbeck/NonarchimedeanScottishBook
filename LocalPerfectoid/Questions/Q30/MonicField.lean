module

public import LocalPerfectoid.Questions.Q30.MonicShift
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Algebra

/-!
# Clearing denominator squares in the projection test

When every element of S has square in R, every fraction in Frac(S)
admits a denominator in R. Thus separating projections on the two
annulus rings extend to separating projections on the fraction fields.
Only the original projections need to be continuous.
-/

public section
namespace ScottishThirty.Disc
open scoped nonZeroDivisors

section Algebra

variable {R S K E ι : Type*} [CommRing R] [CommRing S] [IsDomain R] [IsDomain S]
    [Algebra R S] [Field E] [Algebra S E]

theorem localization_of_squares [IsFractionRing S E]
    (hinj : Function.Injective (algebraMap R S))
    (hsq : ∀ x : S, ∃ a : R, algebraMap R S a = x ^ 2) :
    IsLocalization (Algebra.algebraMapSubmonoid S R⁰) E := by
  have hle : Algebra.algebraMapSubmonoid S R⁰ ≤ S⁰ := by
    rintro _ ⟨x, hx, rfl⟩
    exact mem_nonZeroDivisors_iff_ne_zero.mpr
      ((map_ne_zero_iff _ hinj).mpr (mem_nonZeroDivisors_iff_ne_zero.mp hx))
  have hd (x : S) (hx : x ∈ S⁰) :
      ∃ m ∈ Algebra.algebraMapSubmonoid S R⁰, x ∣ m := by
    obtain ⟨a, ha⟩ := hsq x
    have hn := pow_ne_zero 2 (mem_nonZeroDivisors_iff_ne_zero.mp hx)
    have ha' : a ≠ 0 := fun h ↦ hn (ha.symm.trans (by rw [h, map_zero]))
    exact ⟨x ^ 2, ⟨a, mem_nonZeroDivisors_iff_ne_zero.mpr ha', ha⟩,
      dvd_pow_self _ (by decide : 2 ≠ 0)⟩
  exact (IsLocalization.iff_of_le_of_exists_dvd _ _ hle hd).mpr inferInstance

variable [Field K] [Algebra R K] [IsFractionRing R K] [Algebra R E] [Algebra K E]
    [IsScalarTower R K E] [IsScalarTower R S E]

omit [IsDomain S] in
theorem extend_projections [IsLocalization (Algebra.algebraMapSubmonoid S R⁰) E]
    (D : ι → S →ₗ[R] R) (sep : ∀ x, (∀ i, D i x = 0) → x = 0) :
    ∃ l : ι → E →ₗ[K] K,
      (∀ i x, l i (algebraMap S E x) = algebraMap R K (D i x)) ∧
      (∀ x, (∀ i, l i x = 0) → x = 0) := by
  let l := fun i ↦ IsLocalizedModule.mapExtendScalars R⁰
    (IsScalarTower.toAlgHom R S E).toLinearMap (Algebra.linearMap R K) K (D i)
  have he (i : ι) (x : S) : l i (algebraMap S E x) = algebraMap R K (D i x) := by
    change l i ((IsScalarTower.toAlgHom R S E).toLinearMap x) = _
    unfold l
    rw [IsLocalizedModule.mapExtendScalars_apply_apply, IsLocalizedModule.map_apply]
    rfl
  refine ⟨l, he, ?_⟩
  intro x hx
  obtain ⟨⟨y, m⟩, hy⟩ := IsLocalization.surj (Algebra.algebraMapSubmonoid S R⁰) x
  obtain ⟨a, ha, hm⟩ := m.property
  have hm' : algebraMap R S a = m.val := hm
  have hy' : (algebraMap R K a) • x = algebraMap S E y := by
    rw [Algebra.smul_def, ← IsScalarTower.algebraMap_apply R K E,
      IsScalarTower.algebraMap_apply R S E, hm', mul_comm]
    exact hy
  have y0 : y = 0 := by
    apply sep
    intro i
    apply IsFractionRing.injective R K
    rw [map_zero, ← he, ← hy', map_smul, hx, smul_zero]
  rw [y0, map_zero] at hy'
  exact (smul_eq_zero.mp hy').resolve_left
    (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors ha)

end Algebra

variable {R S : Type} [NormedCommRing R] [NormedCommRing S]
    [IsUltrametricDist R] [IsUltrametricDist S] [NormOneClass R] [NormOneClass S]
    [CompleteSpace R] [CompleteSpace S] [IsDomain R] [IsDomain S] [Algebra R S]
    {K E ι : Type*} [Field K] [Field E] [Algebra R K] [IsFractionRing R K]
    [Algebra S E] [IsFractionRing S E] [Algebra R E] [Algebra K E]
    [IsScalarTower R K E] [IsScalarTower R S E]

/-- Divisibility in the larger fraction field can be tested on every
ordinary coefficient. It suffices to supply separating continuous
projections on the annulus rings and a square in the scalar ring for
each element of the larger ring. -/
theorem IntegralMonic.dvd_iff_projected {P : Polynomial R} (h : IntegralMonic P)
    (he : ∀ x, ‖algebraMap R S x‖ ≤ ‖x‖)
    (hsq : ∀ x : S, ∃ a : R, algebraMap R S a = x ^ 2)
    (D : ι → S →ₗ[R] R) (hc : ∀ i, Continuous (D i))
    (sep : ∀ x, (∀ i, D i x = 0) → x = 0)
    {W : Polynomial K} (hw : W.Monic) (hx : IsCoprime W Polynomial.X)
    (hp : W ∣ P.map (algebraMap R K))
    (F : Series S) (f : ι → Series R) (n : ι → ℕ)
    (hf : ∀ i, coeffOp (D i).toAddMonoidHom (hc i) F = X ^ n i * f i) :
    W.map (algebraMap K E) ∣
      ((h.map (algebraMap R S) he).rem F).map (algebraMap S E) ↔
    ∀ i, W ∣ (h.rem (f i)).map (algebraMap R K) := by
  have hinj : Function.Injective (algebraMap R S) := by
    intro a b h
    apply IsFractionRing.injective R K
    apply (algebraMap K E).injective
    rw [← IsScalarTower.algebraMap_apply R K E, ← IsScalarTower.algebraMap_apply R K E,
      IsScalarTower.algebraMap_apply R S E, IsScalarTower.algebraMap_apply R S E, h]
  let := localization_of_squares (E := E) hinj hsq
  obtain ⟨l, hl, hl'⟩ := extend_projections (E := E) (K := K) D sep
  refine h.dvd_iff_shifted _ he _ _ (fun i ↦ (D i).toAddMonoidHom) hc ?_
    l hl hl' hw hx hp F f n hf
  intro i r x
  change D i (algebraMap R S r * x) = r * D i x
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]

end ScottishThirty.Disc
