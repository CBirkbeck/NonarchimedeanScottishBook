module
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.RingTheory.Adjoin.Polynomial.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.Polynomial.RingDivision

/-! # A single affine modification at a regular pair -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Purity
open Polynomial Function
open scoped nonZeroDivisors

variable {M K : Type} [CommRing M] [CommRing K] [Algebra M K]

namespace Tube

def rel (u q : M) := C u * X - C q

lemma clear (u q : M) (f : M[X]) :
    ∃ n : ℕ, ∃ b : M, rel u q ∣ C u ^ n * f - C b := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨i, a, ha⟩ := hf
    obtain ⟨j, b, hb⟩ := hg
    refine ⟨i + j, u ^ j * a + u ^ i * b, ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, pow_add,
      show C u ^ i * C u ^ j * (f + g) - (C u ^ j * C a + C u ^ i * C b) =
        C u ^ j * (C u ^ i * f - C a) + C u ^ i * (C u ^ j * g - C b) by ring]
    exact dvd_add (dvd_mul_of_dvd_right ha _) (dvd_mul_of_dvd_right hb _)
  | monomial n a =>
    refine ⟨n, a * q ^ n, ?_⟩
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, mul_left_comm, ← mul_pow, ← mul_sub]
    exact dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow _ _ _) _

lemma cancel {u q : M} (hr : u ∈ M⁰) (h : ∀ a, u ∣ q * a → u ∣ a) (f : M[X])
    (hf : rel u q ∣ C u * f) : rel u q ∣ f := by
  obtain ⟨g, hg⟩ := hf
  have hd : C u ∣ C q * g := by
    refine ⟨X * g - f, ?_⟩
    rw [mul_sub, hg, rel, sub_mul, mul_assoc, sub_sub_cancel]
  have hd' : C u ∣ g := (C_dvd_iff_dvd_coeff _ _).mpr fun n ↦ h _ (by
    simpa only [coeff_C_mul] using (C_dvd_iff_dvd_coeff _ _).mp hd n)
  obtain ⟨t, rfl⟩ := hd'
  rw [mul_left_comm] at hg
  refine ⟨t, ?_⟩
  ext i
  exact (isRegular_iff_mem_nonZeroDivisors.mpr hr).left
    (by simpa only [coeff_C_mul] using congrArg (fun z : M[X] ↦ z.coeff i) hg)

theorem relation {u q : M} (hr : u ∈ M⁰) (h : ∀ a, u ∣ q * a → u ∣ a)
    (hi : Injective (algebraMap M K)) {x : K} (hx : algebraMap M K u * x = algebraMap M K q)
    (f : M[X]) : aeval x f = 0 ↔ rel u q ∣ f := by
  have hg : aeval x (rel u q) = 0 := by
    rw [rel, map_sub, map_mul, aeval_C, aeval_C, aeval_X, hx, sub_self]
  constructor
  · intro hf
    obtain ⟨n, b, hb⟩ := clear u q f
    have he := map_dvd (aeval x) hb
    rw [hg, zero_dvd_iff, map_sub, map_mul, hf, mul_zero, zero_sub, neg_eq_zero, aeval_C] at he
    have : b = 0 := hi (he.trans (map_zero _).symm)
    rw [this, map_zero, sub_zero] at hb
    induction n with
    | zero => simpa using hb
    | succ n ih =>
      rw [pow_succ', mul_assoc] at hb
      exact ih (cancel hr h _ hb)
  · rintro ⟨a, rfl⟩
    rw [map_mul, hg, zero_mul]

abbrev part (M : Type) [CommRing M] [Algebra M K] (x : K) := (aeval (R := M) x).range

def proj (M : Type) [CommRing M] [Algebra M K] (x : K) : M[X] →ₐ[M] part M x :=
  (aeval x).rangeRestrict

theorem onto (M : Type) [CommRing M] [Algebra M K] (x : K) : Surjective (proj M x) :=
  AlgHom.rangeRestrict_surjective _

theorem kernel {u q : M} (hr : u ∈ M⁰) (h : ∀ a, u ∣ q * a → u ∣ a)
    (hi : Injective (algebraMap M K)) {x : K} (hx : algebraMap M K u * x = algebraMap M K q) :
    RingHom.ker (proj M x).toRingHom = Ideal.span {rel u q} := by
  ext f
  rw [Ideal.mem_span_singleton, ← relation hr h hi hx, RingHom.mem_ker]
  exact Subtype.ext_iff

end Tube

end ScottishTwenty.Purity
end
