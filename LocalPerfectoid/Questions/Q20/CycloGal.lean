module
public import LocalPerfectoid.Questions.Q20.Fold
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import TauCeti.NumberTheory.Cyclotomic.Irreducible

/-! # The conjugate and polynomial representatives of cyclotomic scalars -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Fourier
open Polynomial

variable {p : ℕ} [hp : Fact p.Prime] {s : ℕ} {ξ : PadicAlgCl p}

theorem gal_pow (hξ : IsPrimitiveRoot ξ (p ^ s)) (q : ℕ) (hq : ¬p ∣ q) :
    ∃ σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p, σ ξ = ξ ^ q := by
  have hu := hξ.pow_of_coprime q ((hp.out.coprime_iff_not_dvd.mpr hq).symm.pow_right _)
  have he := TauCeti.irreducible_cyclotomic_prime_pow_ratPadic p s
  have h : IsConjRoot ℚ_[p] (ξ ^ q) ξ :=
    (hu.minpoly_eq_cyclotomic_of_irreducible he).symm.trans
      (hξ.minpoly_eq_cyclotomic_of_irreducible he)
  exact h.exists_algEquiv

theorem field_repr (hξ : IsPrimitiveRoot ξ (p ^ s)) {z : PadicAlgCl p}
    (hz : z ∈ Subfield.closure (H (PadicAlgCl p) p s : Set _)) :
    ∃ P : ℚ_[p][X], aeval ξ P = z := by
  let E := IntermediateField.adjoin ℚ_[p] ({ξ} : Set (PadicAlgCl p))
  have hE : (H (PadicAlgCl p) p s : Set _) ⊆ (↑E.toSubfield : Set (PadicAlgCl p)) := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := hξ.eq_pow_of_pow_eq_one (mem_H.mp hx)
    exact (E.mem_toSubfield _).mpr (pow_mem (IntermediateField.mem_adjoin_simple_self ℚ_[p] ξ) i)
  have h : z ∈ E.toSubalgebra := (Subfield.closure_le.mpr hE) hz
  have he : IsAlgebraic ℚ_[p] ξ := Algebra.IsAlgebraic.isAlgebraic ξ
  unfold E at h
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic he,
    Algebra.adjoin_singleton_eq_range_aeval] at h
  exact h

end ScottishTwenty.Fourier
end
