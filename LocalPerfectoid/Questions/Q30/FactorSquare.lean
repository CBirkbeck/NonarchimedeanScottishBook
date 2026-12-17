module

public import LocalPerfectoid.Questions.Q30.MonicShift
public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-!
# Reduction of disc series at a polynomial factor

Weierstrass remainders are additive. After mapping their coefficients
and reducing modulo a factor of the divisor, they are multiplicative as
well. This lets us detect a factor on a series by testing its square on
the squared series, using a monic divisor of sufficient multiplicity.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty

open Disc
open scoped Polynomial

variable {R : Type} [NormedCommRing R] [IsUltrametricDist R] [NormOneClass R]
  {P Q : R[X]}

namespace Disc.IntegralMonic

theorem pow (hP : IntegralMonic P) (m : ℕ) : IntegralMonic (P ^ m) where
  monic := hP.monic.pow m
  bound i := by
    rw [← entry_poly, map_pow]
    exact (entry_bound _ _).trans ((norm_pow_le _ _).trans (by rw [hP.norm_poly,one_pow]))

variable [CompleteSpace R] (hP : IntegralMonic P)

include hP in
theorem poly_dvd_iff (f : R[X]) : poly P ∣ poly f ↔ P ∣ f := by
  rw [← hP.rem_eq_zero_iff_dvd, hP.rem_poly, Polynomial.modByMonic_eq_zero_iff_dvd hP.monic]

theorem dvd_sub_rem (x : Series R) : poly P ∣ x - poly (hP.rem x) :=
  ⟨hP.quot x, sub_eq_iff_eq_add.mpr (hP.division x).symm⟩

theorem dvd_rem_poly_sub (f : R[X]) : P ∣ hP.rem (poly f) - f := by
  rw [← hP.poly_dvd_iff, map_sub, dvd_sub_comm]
  exact hP.dvd_sub_rem _

theorem dvd_rem_mul_sub (x y : Series R) : P ∣ hP.rem (x*y) - hP.rem x * hP.rem y := by
  rw [← hP.poly_dvd_iff, map_sub, map_mul poly]
  have h : poly P ∣ x*y - poly (hP.rem x) * poly (hP.rem y) := by
    rw [show x*y - poly (hP.rem x) * poly (hP.rem y) =
      (x - poly (hP.rem x)) * y + poly (hP.rem x) * (y - poly (hP.rem y)) by
      rw [sub_mul,mul_sub,sub_add_sub_cancel]]
    exact dvd_add (dvd_mul_of_dvd_left (hP.dvd_sub_rem x) _)
      (dvd_mul_of_dvd_right (hP.dvd_sub_rem y) _)
  simpa only [sub_sub_sub_cancel_left] using dvd_sub h (hP.dvd_sub_rem (x*y))

theorem dvd_rem_sub_rem (hQ : IntegralMonic Q) (hPQ : P ∣ Q) (x : Series R) :
    P ∣ hQ.rem x - hP.rem x := by
  rw [← hP.poly_dvd_iff, map_sub]
  have h := (map_dvd poly hPQ).trans (hQ.dvd_sub_rem x)
  simpa only [sub_sub_sub_cancel_left] using dvd_sub (hP.dvd_sub_rem x) h

end Disc.IntegralMonic

namespace QuadraticFactor

variable [CompleteSpace R] {K : Type*} [Field K] (ι : R →+* K) (hP : IntegralMonic P)
  {q : K[X]} (hq : q ∣ P.map ι)

include hq in
theorem rem_mul_dvd (x y : Series R) :
    q ∣ (hP.rem (x*y)).map ι - (hP.rem x).map ι * (hP.rem y).map ι := by
  rw [← Polynomial.map_mul, ← Polynomial.map_sub]
  exact hq.trans (Polynomial.map_dvd ι (hP.dvd_rem_mul_sub x y))

/-- The actual morphism to the factor algebra. No norm or continuity
assumption is imposed on the coefficient homomorphism. -/
def factorHom (hq : q ∣ P.map ι) : Series R →+* K[X] ⧸ Ideal.span {q} where
  toFun x := Ideal.Quotient.mk _ ((hP.rem x).map ι)
  map_zero' := by rw [map_zero,Polynomial.map_zero,map_zero]
  map_add' x y := by rw [map_add,Polynomial.map_add,map_add]
  map_mul' x y := by
    rw [← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton]
    exact rem_mul_dvd ι hP hq x y
  map_one' := by
    have hd := hq.trans (Polynomial.map_dvd ι (hP.dvd_rem_poly_sub 1))
    rw [map_one,Polynomial.map_sub,Polynomial.map_one] at hd
    rw [← map_one (Ideal.Quotient.mk (Ideal.span {q})),Ideal.Quotient.eq,
      Ideal.mem_span_singleton]
    exact hd

theorem factorHom_eq_zero (hq : q ∣ P.map ι) (x : Series R) :
    factorHom ι hP hq x = 0 ↔ q ∣ (hP.rem x).map ι :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

theorem factorHom_poly (hq : q ∣ P.map ι) (f : R[X]) :
    factorHom ι hP hq (poly f) = Ideal.Quotient.mk _ (f.map ι) := by
  apply Ideal.Quotient.eq.mpr
  rw [Ideal.mem_span_singleton,← Polynomial.map_sub]
  exact hq.trans (Polynomial.map_dvd ι (hP.dvd_rem_poly_sub f))

include hq in
theorem rem_pow_dvd (x : Series R) (n : ℕ) :
    q ∣ (hP.rem (x^n)).map ι - ((hP.rem x).map ι)^n := by
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, map_pow (Ideal.Quotient.mk _)]
  exact map_pow (factorHom ι hP hq) x n

variable {m k : ℕ}

omit [IsUltrametricDist R] [NormOneClass R] [CompleteSpace R] in
include hq in
theorem factor_pow_dvd (hk : k ≤ m) : q^k ∣ (P^m).map ι := by
  rw [Polynomial.map_pow]
  exact (pow_dvd_pow _ hk).trans (pow_dvd_pow_of_dvd hq m)

/-- Reduction modulo any power of q up to the exponent of P used
for the Weierstrass division. -/
def factorPowHom (hPm : IntegralMonic (P^m)) (hq : q ∣ P.map ι) (hk : k ≤ m) :
    Series R →+* K[X] ⧸ Ideal.span {q ^ k} :=
  factorHom ι hPm (factor_pow_dvd ι hq hk)

theorem factorPowHom_apply (hPm : IntegralMonic (P^m)) (hq : q ∣ P.map ι)
    (hk : k ≤ m) (x : Series R) :
    factorPowHom ι hPm hq hk x = Ideal.Quotient.mk _ ((hPm.rem x).map ι) := rfl

include hq in
theorem rem_mul_pow_dvd (hPm : IntegralMonic (P^m)) (hk : k ≤ m) (x y : Series R) :
    q^k ∣ (hPm.rem (x*y)).map ι - (hPm.rem x).map ι * (hPm.rem y).map ι :=
  rem_mul_dvd ι hPm (factor_pow_dvd ι hq hk) x y

/-- Even before reducing at q the additive congruence is exact. -/
theorem rem_add_map (x y : Series R) :
    (hP.rem (x+y)).map ι = (hP.rem x).map ι + (hP.rem y).map ι := by
  rw [map_add,Polynomial.map_add]

include hq in
theorem rem_dvd_iff_of_dvd (hQ : IntegralMonic Q) (hPQ : P ∣ Q) (x : Series R) :
    q ∣ (hQ.rem x).map ι ↔ q ∣ (hP.rem x).map ι := by
  apply dvd_iff_dvd_of_dvd_sub
  rw [← Polynomial.map_sub]
  exact hq.trans (Polynomial.map_dvd ι (hP.dvd_rem_sub_rem hQ hPQ x))

include hq in
/-- Detect q on x by testing its k-th power on the k-th power of x.
No irreducibility or separability is needed. -/
theorem rem_power_dvd_iff (hPm : IntegralMonic (P^m)) (hk : k ≤ m) (hk₀ : k ≠ 0)
    (x : Series R) : q^k ∣ (hPm.rem (x^k)).map ι ↔ q ∣ (hP.rem x).map ι := by
  rw [dvd_iff_dvd_of_dvd_sub (rem_pow_dvd ι hPm (factor_pow_dvd ι hq hk) x k),
    UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd hk₀]
  exact rem_dvd_iff_of_dvd ι hP hq hPm (dvd_pow_self _ (by omega)) x

include hq in
theorem rem_square_dvd_iff (hPcube : IntegralMonic (P^3)) (x : Series R) :
    q^2 ∣ (hPcube.rem (x^2)).map ι ↔ q ∣ (hP.rem x).map ι :=
  rem_power_dvd_iff ι hP hq hPcube (by decide : 2 ≤ 3) (by decide) x

end QuadraticFactor
end ScottishThirty
end
