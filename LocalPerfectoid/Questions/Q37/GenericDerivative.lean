module

public import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

/-!
# A derivation on a generically finite component in characteristic zero

The ambient ring may have nilpotents and other components. We work with
a single minimal prime, without assuming that the completion used in the
application is reduced.
-/

@[expose] public section
namespace ScottishThirtySeven.Horizontal
open Polynomial

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (P : Ideal S) [P.IsPrime] [CharZero (S ⧸ P)]

omit [CharZero (S ⧸ P)] in
private theorem annihilate_power (hP : P ∈ minimalPrimes S) {x : S} (hx : x ∈ P) :
    ∃ (n : ℕ) (s : S), s ∉ P ∧ s * x ^ n = 0 := by
  let L := Localization.AtPrime P
  have h : P.map (algebraMap S L) ≤ (⊥ : Ideal L).radical := by
    rw [← IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes L P ⊥ hP, Ideal.map_bot]
  obtain ⟨n,hn⟩ := h (Ideal.mem_map_of_mem (algebraMap S L) hx)
  rw [← map_pow, Ideal.mem_bot, IsLocalization.map_eq_zero_iff P.primeCompl] at hn
  obtain ⟨s,hs⟩ := hn
  exact ⟨n,s,s.property,hs⟩

omit [P.IsPrime] in
private theorem nat_notMem (n : ℕ) (hn : n ≠ 0) : (n : S) ∉ P := by
  intro h
  have : (n : S ⧸ P) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk P)]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr h
  exact hn (Nat.cast_eq_zero.mp this)

variable (D : Derivation R S S)

theorem derivation_mem (hP : P ∈ minimalPrimes S) {x : S} (hx : x ∈ P) : D x ∈ P := by
  by_contra hD
  obtain ⟨n,s,hs,he⟩ := annihilate_power P hP hx
  induction n generalizing s with
  | zero =>
    rw [pow_zero,mul_one] at he
    exact hs (he.symm ▸ P.zero_mem)
  | succ n ih =>
    have ht : (↑(n+1 : ℕ) : S) ∉ P := nat_notMem P _ (Nat.succ_ne_zero n)
    let a := s * (n+1 : S) * D x + x * D s
    have ha : a ∉ P := by
      intro h
      have h' : s * (n+1 : S) * D x ∈ P :=
        (P.add_mem_iff_left (P.mul_mem_right _ hx)).mp h
      rw [Nat.cast_add, Nat.cast_one] at ht
      exact hD ((inferInstance : P.IsPrime).mem_or_mem h' |>.resolve_left
        fun e ↦ ht (((inferInstance : P.IsPrime).mem_or_mem e).resolve_left hs))
    apply ih a ha
    have hd := congrArg D he
    rw [map_zero, D.leibniz, D.leibniz_pow, Nat.add_sub_cancel, nsmul_eq_mul,
      smul_eq_mul,smul_eq_mul,smul_eq_mul, Nat.cast_add, Nat.cast_one, pow_succ] at hd
    unfold a
    rw [add_mul]
    exact Eq.trans (by congr 1 <;> ac_rfl) hd

private theorem derivative_outside {x : S} (hP : P ∈ minimalPrimes S) (hx : D x ∉ P)
    (n : ℕ) (f : R[X]) (h : f.natDegree ≤ n)
    (hc : algebraMap R S (f.coeff n) ∉ P) : aeval x f ∉ P := by
  induction n generalizing f with
  | zero =>
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h), aeval_C]
    exact hc
  | succ n ih =>
    intro he
    have hd := derivation_mem P D hP he
    rw [D.map_aeval, smul_eq_mul] at hd
    refine ih f.derivative ((natDegree_derivative_le _).trans (Nat.sub_le_iff_le_add.mpr h))
      ?_ (((inferInstance : P.IsPrime).mem_or_mem hd).resolve_right hx)
    rw [coeff_derivative,map_mul,map_add (algebraMap R S),map_natCast,map_one]
    have ht := nat_notMem P _ (Nat.succ_ne_zero n)
    rw [Nat.cast_succ] at ht
    exact fun e ↦ ht (((inferInstance : P.IsPrime).mem_or_mem e).resolve_left hc)

/-- Integrality on just this component forces the derivation to vanish there. -/
theorem derivation_integral (hP : P ∈ minimalPrimes S) (x : S)
    (hx : IsIntegral R (Ideal.Quotient.mk P x)) : D x ∈ P := by
  obtain ⟨f,hf,he⟩ := hx
  change aeval (Ideal.Quotient.mkₐ R P x) f = 0 at he
  rw [aeval_algHom_apply] at he
  by_contra h
  apply derivative_outside P D hP h f.natDegree f le_rfl _ (Ideal.Quotient.eq_zero_iff_mem.mp he)
  rw [show f.coeff f.natDegree = 1 from hf, map_one]
  exact (inferInstance : P.IsPrime).one_notMem

/-- A derivation extending to a completion vanishes on the original
domain if one integral component still contains that domain. -/
theorem zero_on_source (hP : P ∈ minimalPrimes S) [Algebra.IsIntegral R (S ⧸ P)]
    {A : Type*} [CommRing A] (f : A →+* S)
    (hf : Function.Injective ((Ideal.Quotient.mk P).comp f))
    (d : A → A) (hd : ∀ x, D (f x) = f (d x)) : d = 0 := by
  funext x
  apply hf
  change Ideal.Quotient.mk P (f (d x)) = Ideal.Quotient.mk P (f 0)
  rw [← hd, map_zero, map_zero]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    (derivation_integral P D hP (f x) (Algebra.IsIntegral.isIntegral _))

end ScottishThirtySeven.Horizontal
