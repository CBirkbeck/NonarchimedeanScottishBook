module
public import LocalPerfectoid.Questions.Q20.Coefficient
public import LocalPerfectoid.Questions.Q20.KummerTrace
import TauCeti.NumberTheory.Padics.FractionField

/-! # A common splitting algebra over the generic fibre -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Fourier
open Polynomial
open Kummer

universe u
variable {p : ℕ} [hp : Fact p.Prime] {S R : Type u} [CommRing S] [CommRing R] [Algebra S R]

/-- Extend the integral scalar morphism after inverting p. -/
theorem rational_constants [IsAdicComplete (Ideal.span {(p : S)}) S] (hR : IsUnit (p : R)) :
    ∃ α : ℚ_[p] →+* R, ∀ a : ℤ_[p],
       α (PadicInt.Coe.ringHom a) = algebraMap S R (constants p S a) := by
  let g := (algebraMap S R).comp (constants p S)
  have h : IsUnit (g (p : ℤ_[p])) := by rw [map_natCast]; exact hR
  exact ⟨IsLocalization.Away.lift (p : ℤ_[p]) h, IsLocalization.Away.lift_eq (p : ℤ_[p]) h⟩

/-- Extend scalars by a field extension and a monic root. Both steps
are injective, even when the base is disconnected or nonreduced. -/
theorem common_algebra [Nontrivial R] (α : ℚ_[p] →+* R) (x : Sˣ) (s : ℕ) :
    ∃ (B : Type u) (_ : CommRing B) (ρ : R →+* B) (φ : PadicAlgCl p →+* B) (U : B),
      Function.Injective ρ ∧ U ^ (p ^ s) = ρ (algebraMap S R x.val) ∧
      ∀ r, φ (algebraMap ℚ_[p] (PadicAlgCl p) r) = ρ (α r) := by
  let := α.toAlgebra
  let A := TensorProduct ℚ_[p] R (PadicAlgCl p)
  let i : R →ₐ[ℚ_[p]] A := Algebra.TensorProduct.includeLeft
  let j : PadicAlgCl p →ₐ[ℚ_[p]] A := Algebra.TensorProduct.includeRight
  have hi : Function.Injective i := Algebra.TensorProduct.includeLeft_injective
    (algebraMap ℚ_[p] (PadicAlgCl p)).injective
  let : Nontrivial A := hi.nontrivial
  let ψ := i.toRingHom.comp (algebraMap S R)
  let B := Data.full (p ^ s) ψ x
  let ι := algebraMap A B
  have hn : p ^ s ≠ 0 := pow_ne_zero _ hp.out.ne_zero
  have hι : Function.Injective ι := by
    apply AdjoinRoot.of.injective_of_monic_of_degree_pos (monic_X_pow_sub_C _ hn)
    rw [degree_eq_natDegree (monic_X_pow_sub_C _ hn).ne_zero, natDegree_X_pow_sub_C]
    exact_mod_cast Nat.pos_of_ne_zero hn
  refine ⟨B, inferInstance, ι.comp i.toRingHom, ι.comp j.toRingHom, Data.generator (p ^ s) ψ x,
    hι.comp hi, Data.generator_pow ψ x, fun r ↦ ?_⟩
  exact congrArg ι ((j.commutes r).trans (i.commutes r).symm)

end ScottishTwenty.Fourier
end
