module

public import Mathlib.RingTheory.MvPolynomial.Expand
public import Mathlib.RingTheory.Localization.Ideal

/-! Divisibility by a root of p on polynomial rings and localizations. -/

@[expose] public section
namespace ScottishForty
open MvPolynomial

variable (p : ℕ) [hp : Fact p.Prime] {R : Type*} [CommRing R]

/-- The polynomial case follows by recovering each p-th power of a coefficient
modulo p. The polynomial may use an arbitrary set of variables. -/
theorem polynomial_relative {ι : Type*} (v : R) (hv : Associated (v ^ p) (p : R))
    (hR : ∀ x : R, v ^ p ∣ x ^ p → v ∣ x)
    (x : MvPolynomial ι R) (hx : C v ^ p ∣ x ^ p) : C v ∣ x := by
  let I : Ideal R := Ideal.span {(p : R)}
  let q := Ideal.Quotient.mk I
  have hq : q (v ^ p) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mem_span_singleton.mpr hv.symm.dvd)
  rw [C_dvd_iff_dvd_coeff]
  intro i
  apply hR
  apply hv.dvd.trans
  apply Ideal.mem_span_singleton.mp
  apply (Ideal.Quotient.eq_zero_iff_mem (I := I)).mp
  rcases subsingleton_or_nontrivial (R ⧸ I) with h | h
  · exact Subsingleton.elim _ _
  have : CharP (R ⧸ I) p := (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
    rw [← map_natCast q]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)))
  have h : MvPolynomial.map q x ^ p = 0 := by
    obtain ⟨y, hy⟩ := hx
    rw [← map_pow, hy, map_mul, ← map_pow C, map_C, hq, map_zero, zero_mul]
  rw [← map_frobenius_expand p] at h
  have hi := congrArg (fun z : MvPolynomial ι (R ⧸ I) ↦ z.coeff (p • i)) h
  rw [coeff_map, coeff_expand_smul p hp.out.ne_zero, coeff_map, frobenius_def] at hi
  rw [map_pow]
  simpa using hi

/-- Clear denominators, multiplying by an additional power of the numerator
of the clearing factor to bring the equation into p-th power form. -/
theorem localization_relative {B : Type*} [CommRing B] [Algebra R B] (S : Submonoid R)
    [IsLocalization S B] (v : R) (hR : ∀ x : R, v ^ p ∣ x ^ p → v ∣ x) (x : B)
    (hx : algebraMap R B v ^ p ∣ x ^ p) : algebraMap R B v ∣ x := by
  obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq S x
  rw [← IsLocalization.mk'_pow, ← map_pow, ← Ideal.mem_span_singleton,
    ← Set.image_singleton, ← Ideal.map_span, IsLocalization.mk'_mem_map_algebraMap_iff S] at hx
  obtain ⟨u, hu, h⟩ := hx
  rw [← Ideal.mem_span_singleton, ← Set.image_singleton, ← Ideal.map_span,
    IsLocalization.mk'_mem_map_algebraMap_iff S]
  refine ⟨u, hu, Ideal.mem_span_singleton.mpr (hR _ ?_)⟩
  rw [mul_pow]
  exact (Ideal.mem_span_singleton.mp h).trans
    (mul_dvd_mul (dvd_pow_self _ hp.out.ne_zero) (dvd_refl _))

/-- It suffices to check a divisibility in one distinguished neighbourhood
of each maximal ideal. -/
theorem dvd_of_away {v x : R}
    (h : ∀ m : Ideal R, m.IsMaximal → ∃ f ∉ m,
      algebraMap R (Localization.Away f) v ∣ algebraMap R (Localization.Away f) x) :
    v ∣ x := by
  let I : Ideal R := Ideal.span {v}
  have ht : I.colon {x} = ⊤ := by
    by_contra hn
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hn
    obtain ⟨f, hf, hfx⟩ := h m hm
    rw [← Ideal.mem_span_singleton, ← Set.image_singleton, ← Ideal.map_span,
      IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers f)] at hfx
    obtain ⟨_, ⟨n, rfl⟩, hmem⟩ := hfx
    exact hf (hm.isPrime.mem_of_pow_mem n
      (hle (Submodule.mem_colon_singleton.mpr hmem)))
  apply Ideal.mem_span_singleton.mp
  have h₁ : (1 : R) ∈ I.colon {x} := ht.symm ▸ Submodule.mem_top
  simpa using Submodule.mem_colon_singleton.mp h₁

end ScottishForty
