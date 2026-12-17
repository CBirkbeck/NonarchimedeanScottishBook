module
public import Mathlib.RingTheory.PowerSeries.Basic

/-! # Multiplicative closure of the coefficient equations

Both maps differentiate along the same restriction. Writing the recurrence
as an identity of formal series avoids any summability assumption on
the two derivatives.
-/
@[expose] public section
noncomputable section

namespace ScottishThirty.Deformation
open PowerSeries

variable {R S : Type*} [CommRing R] [CommRing S]

def translate (d : R →+ S) (a : ℕ → R) : PowerSeries S := mk fun n ↦ d (a n)

theorem translate_mul (e : R →+* S) (d : R →+ S)
    (hd : ∀ x y, d (x * y) = e x * d y + d x * e y)
    (a b c : ℕ → R) (hc : ∀ n, c n = ∑ i ∈ Finset.antidiagonal n, a i.1 * b i.2) :
    translate d c = translate e.toAddMonoidHom a * translate d b +
      translate d a * translate e.toAddMonoidHom b := by
  ext n
  rw [map_add, coeff_mul, coeff_mul, ← Finset.sum_add_distrib]
  simp only [translate,coeff_mk,hc,map_sum,hd]
  rfl

def Along (v d : R →+ S) (z : S) (a : ℕ → R) : Prop :=
  v (a 0) = 0 ∧ ∀ n, v (a (n+1)) = z * d (a n)

theorem along_iff (v d : R →+ S) (z : S) (a : ℕ → R) :
    Along v d z a ↔ translate v a = (C z * translate d a) * X := by
  constructor
  · rintro ⟨h,h'⟩
    ext n
    cases n with
    | zero =>
      rw [coeff_zero_mul_X]
      simpa only [translate,coeff_mk] using h
    | succ n =>
      rw [coeff_succ_mul_X,coeff_C_mul]
      simpa only [translate,coeff_mk] using h' n
  intro h
  constructor
  · have he := congrArg (coeff 0) h
    rw [coeff_zero_mul_X] at he
    simpa only [translate,coeff_mk] using he
  intro n
  have he := congrArg (coeff (n+1)) h
  rw [coeff_succ_mul_X, coeff_C_mul] at he
  simpa only [translate,coeff_mk] using he

theorem along_mul (e : R →+* S) (v d : R →+ S)
    (hv : ∀ x y, v (x * y) = e x * v y + v x * e y)
    (hd : ∀ x y, d (x * y) = e x * d y + d x * e y)
    (z : S) (a b c : ℕ → R)
    (hc : ∀ n, c n = ∑ i ∈ Finset.antidiagonal n, a i.1 * b i.2)
    (ha : Along v d z a) (hb : Along v d z b) : Along v d z c := by
  rw [along_iff] at ha hb ⊢
  rw [translate_mul e v hv a b c hc,translate_mul e d hd a b c hc,ha,hb,
    mul_add, add_mul]
  congr 1 <;> ac_rfl

end ScottishThirty.Deformation
end
