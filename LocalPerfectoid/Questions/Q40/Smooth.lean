module

public import LocalPerfectoid.Questions.Q40.Polynomial
public import LocalPerfectoid.Questions.Q40.Relative
public import Mathlib.RingTheory.Unramified.LocalStructure

/-! Injectivity of the relative p-th power test under smooth base change. -/

@[expose] public section

namespace ScottishForty
open MvPolynomial TauCeti TauCeti.Perfectoid

variable (p : ℕ) [Fact p.Prime] {R B : Type} [CommRing R] [CommRing B] [Algebra R B]

/-- Pass from polynomial algebras to an arbitrary smooth algebra by
standard étale charts on distinguished opens covering its source. -/
theorem smooth_relative [Algebra.Smooth R B] (v : R)
    (hv : Associated (v ^ p) (p : R)) (hR : ∀ x : R, v ^ p ∣ x ^ p → v ∣ x)
    (x : B) (hx : algebraMap R B v ^ p ∣ x ^ p) : algebraMap R B v ∣ x := by
  apply dvd_of_away
  intro m hm
  obtain ⟨f, hf, n, _, _, _⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := R) (p := m)
  refine ⟨f, hf, ?_⟩
  let L := Localization.Away f
  let P := MvPolynomial (Fin n) R
  have hw : Associated (C v ^ p : P) (p : P) := by
    simpa only [map_pow, map_natCast] using hv.map (C : R →+* P)
  have he : algebraMap B L (algebraMap R B v) = algebraMap P L (C v) := by
    rw [← IsScalarTower.algebraMap_apply R B L, IsScalarTower.algebraMap_apply R P L]
    rfl
  rw [he]
  apply etale_relative p _ hw (polynomial_relative p v hv hR)
  simpa only [map_pow, he] using map_dvd (algebraMap B L) hx

/-- The power test on a smooth algebra over an integral perfectoid ring. -/
theorem smooth_integral [IsIntegralPerfectoid p R] [Algebra.Smooth R B]
    (v : R) (hv : Associated (v ^ p) (p : R))
    (x : B) (hx : algebraMap R B v ^ p ∣ x ^ p) : algebraMap R B v ∣ x :=
  smooth_relative p v hv (integral_relative p v hv) x hx

end ScottishForty
