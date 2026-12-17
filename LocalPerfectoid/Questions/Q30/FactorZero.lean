module

public import LocalPerfectoid.Questions.Q30.FactorSquare

/-!
# The factor over the zero section

An irreducible factor vanishing at zero is associated to X. Division
by a polynomial divisible by its m-th power leaves the first m disc
coefficients unchanged, even if the coefficient embedding is unbounded.
-/

@[expose] public section
namespace ScottishThirty.QuadraticFactor

open Disc
open scoped Polynomial

variable {R : Type} [NormedCommRing R] [IsUltrametricDist R] [NormOneClass R]
    [CompleteSpace R] {K : Type*} [Field K] (ι : R →+* K) (hi : Function.Injective ι)
    {P : R[X]} (hP : IntegralMonic P) {q : K[X]} (hp : Prime q)

include hp in
private theorem zero_factor_assoc (hq : q.coeff 0 = 0) :
    Associated (Polynomial.X : K[X]) q :=
  Polynomial.prime_X.associated_of_dvd hp (Polynomial.X_dvd_iff.mpr hq)

include hp hi in
theorem zero_factor_coeff {m : ℕ} (hdiv : q ^ m ∣ P.map ι)
    (hq : q.coeff 0 = 0) (x : Series R) {n : ℕ} (hn : n < m) :
    (hP.rem x).coeff n = entry n x := by
  have h : (Polynomial.X : K[X]) ^ m ∣ P.map ι :=
    (zero_factor_assoc hp hq).pow_pow.dvd_iff_dvd_left.mpr hdiv
  have hd (i : ℕ) (hi' : i < m) : P.coeff i = 0 := by
    have he := Polynomial.X_pow_dvd_iff.mp h i hi'
    rw [Polynomial.coeff_map, map_eq_zero_iff ι hi] at he
    exact he
  have hz : entry n (poly P * hP.quot x) = 0 := by
    rw [entry_mul]
    apply Finset.sum_eq_zero
    rintro ⟨i,j⟩ hij
    have he : i + j = n := Finset.mem_antidiagonal.mp hij
    change entry i (poly P) * entry j (hP.quot x) = 0
    rw [entry_poly,hd i (by omega),zero_mul]
  have he := congrArg (entry n) (hP.division x)
  rwa [map_add,hz,zero_add,entry_poly] at he

include hp hi in
/-- The entire order filtration can be tested on the polynomial remainder
up to the multiplicity present in the Weierstrass divisor. -/
theorem zero_factor_pow_iff {m : ℕ} (hdiv : q ^ m ∣ P.map ι)
    (hq : q.coeff 0 = 0) (x : Series R) :
    q ^ m ∣ (hP.rem x).map ι ↔ ∀ n < m, entry n x = 0 := by
  rw [← (zero_factor_assoc hp hq).pow_pow.dvd_iff_dvd_left,
    Polynomial.X_pow_dvd_iff]
  refine forall_congr' fun n ↦ forall_congr' fun hn ↦ ?_
  rw [Polynomial.coeff_map, map_eq_zero_iff ι hi,zero_factor_coeff ι hi hP hp hdiv hq x hn]

include hp hi in
theorem zero_factor_iff (hdiv : q ∣ P.map ι) (hq : q.coeff 0 = 0) (x : Series R) :
    q ∣ (hP.rem x).map ι ↔ entry 0 x = 0 := by
  simpa using zero_factor_pow_iff ι hi hP hp (m := 1) (by simpa using hdiv) hq x

end ScottishThirty.QuadraticFactor
