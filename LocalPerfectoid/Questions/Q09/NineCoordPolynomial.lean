module

public import LocalPerfectoid.Questions.Q09.NineCoordModule
public import LocalPerfectoid.Questions.Q09.NineShift

@[expose] public section

noncomputable section
namespace ScottishNine
open Coord

namespace Coord

private abbrev coeffMap := Polynomial.mapRingHom (algebraMap R S)

private theorem coeff_C (r : R) :
    coeffMap (Polynomial.C r) = Polynomial.C (algebraMap R S r) :=
  Polynomial.map_C _

private theorem coeff_real (r : ℝ) :
    coeffMap (algebraMap ℝ (Polynomial R) r) = algebraMap ℂ (Polynomial S) (r : ℂ) := by
  rw [Polynomial.algebraMap_apply, coeff_C, ← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply ℝ ℂ S, Polynomial.algebraMap_apply]
  rfl

private theorem coeff_X : coeffMap Polynomial.X = Polynomial.X := Polynomial.map_X _

private theorem coeff_linear :
    ∃ (r t : Polynomial R) (a b : ℂ),
      Polynomial.C X = a • coeffMap r + b • coeffMap t := by
  obtain ⟨r, t, a, b, h⟩ := exists_linear
  refine ⟨Polynomial.C r, Polynomial.C t, a, b, ?_⟩
  rw [coeff_C, coeff_C, Polynomial.smul_C, Polynomial.smul_C, ← map_add, ← h]

end Coord

/-- The algebraic data for the square-zero counterexample. Adjoining the
parameter turns the original module into a sum of shifts of unbounded
length. Each real denominator still admits division after killing torsion.
The complex denominator is injective modulo every power of the parameter,
and its cokernel survives at arbitrarily deep levels. -/
theorem exists_polynomial_model :
    ∃ (R S : Type) (_ : CommRing R) (_ : CommRing S) (_ : IsDomain R)
      (_ : Algebra ℝ R) (_ : Algebra.FiniteType ℝ R) (_ : Algebra ℂ S)
      (f : R →+* S) (N : Type) (_ : AddCommGroup N) (_ : Module S N) (π : R) (x : S),
      π ≠ 0 ∧
      (∀ a : ℝ, f (algebraMap ℝ R a) = algebraMap ℂ S (a : ℂ)) ∧
      (∃ (r t : R) (a b : ℂ), x = a • f r + b • f t) ∧
      (∀ a : R, ∀ m : N, ∃ k : ℕ, ∃ n : N, (f a)^k • (f a • n - m) = 0) ∧
      (∀ (d : ℕ) (m n : N), x • m = (f π)^d • n → ∃ u : N, m = (f π)^d • u) ∧
      (∀ d : ℕ, ∃ m : N, ∀ n u : N, (f π)^d • m ≠ x • n + (f π)^(d+1) • u) := by
  obtain ⟨M, g, m, hi, hs, hdiv⟩ := Coord.exists_module
  refine ⟨Polynomial R, Polynomial S, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, coeffMap, NineShift S M, inferInstance,
    inferInstance, Polynomial.X, Polynomial.C X, Polynomial.X_ne_zero, coeff_real,
    coeff_linear, ?_, ?_, ?_⟩
  · intro a
    apply shift_inv (coeffMap a)
    change ∀ m : M, ∃ k : ℕ, ∃ n : M, (a.map (algebraMap R S)).coeff 0 ^ k •
      ((a.map (algebraMap R S)).coeff 0 • n - m) = 0
    rw [Polynomial.coeff_map]
    exact hdiv (a.coeff 0)
  · rw [coeff_X]
    exact shift_inj X hi
  · rw [coeff_X]
    exact shift_miss X hs

end ScottishNine
