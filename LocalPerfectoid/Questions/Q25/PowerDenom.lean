module

public import LocalPerfectoid.Questions.Q25.PowerFamily

/-! # Clearing the denominators of a generic power basis -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.EqualChar

open Function TauCeti Module

variable {A : Type} [CommRing A] [IsDomain A] (p : ℕ) [hp : Fact p.Prime]
    [CharP A p] (e : ℕ) (hf : (iterateFrobenius A p e).Finite)

local notation "F" => FractionRing A
local notation "ι" => algebraMap A (FractionRing A)
local notation "G" => iterateFrobenius A p e

theorem generators_aux {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (hφ : φ.Finite) :
    ∃ (n : ℕ) (a : Fin n → S), ∀ x : S, ∃ y : Fin n → R, ∑ i, φ (y i) * a i = x := by
  let := φ.toAlgebra
  have : Module.Finite R S := hφ
  obtain ⟨n, a, ha⟩ := Module.Finite.exists_fin (R := R) (M := S)
  refine ⟨n, a, fun x ↦ ?_⟩
  exact (Submodule.mem_span_range_iff_exists_fun R).mp (ha.ge (Submodule.mem_top (x := x)))

omit [IsDomain A] in
include hf in
theorem generators :
    ∃ (n : ℕ) (a : Fin n → A), ∀ x : A, ∃ y : Fin n → A, ∑ i, (y i) ^ (p ^ e) * a i = x := by
  exact generators_aux _ hf

include hf in
theorem fraction_finite [CharP (FractionRing A) p] :
    (iterateFrobenius F p e).Finite := by
  obtain ⟨n, a, ha⟩ := generators p e hf
  exact (degree_span (iterateFrobenius F p e) (fun i ↦ ι (a i))
    (span_fraction _ (pow_ne_zero e hp.out.ne_zero) a ha)).1

variable {I : Type} [Fintype I] (t : I → A)

include hf in
theorem clear (ht : ∀ x : F, ∃ y : I → F, ∑ i, (y i) ^ (p ^ e) * ι (t i) = x) :
    ∃ h : A, h ≠ 0 ∧ ∀ x : A, ∃ z : I → A, ∑ i, (z i) ^ (p ^ e) * t i = h ^ (p ^ e) * x := by
  obtain ⟨n, a, ha⟩ := generators p e hf
  choose b hb using fun j ↦ ht (ι (a j))
  obtain ⟨h, hh⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors A)
    (fun ji : Fin n × I ↦ b ji.1 ji.2)
  choose c hc using hh
  have he (j : Fin n) (i : I) : ι (c (j, i)) = ι h * b j i :=
    (hc (j, i)).trans (Algebra.smul_def _ _)
  have hsum (j : Fin n) : ∑ i, G (c (j, i)) * t i = G h * a j := by
    apply IsFractionRing.injective A F
    simp only [iterateFrobenius_def, map_sum, map_mul, map_pow, he, mul_pow, mul_assoc,
      ← Finset.mul_sum, hb]
  refine ⟨h, nonZeroDivisors.ne_zero h.property, fun x ↦ ?_⟩
  obtain ⟨y, hy⟩ := ha x
  refine ⟨fun i ↦ ∑ j, y j * c (j, i), ?_⟩
  change ∑ i, G (∑ j, y j * c (j, i)) * t i = G h * x
  simp only [map_sum, Finset.sum_mul, map_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hsum]
  change ∑ j, G (y j) * (G h * a j) = G h * x
  rw [← hy, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ ↦ mul_left_comm _ _ _)

include hf in
theorem denominator [Nonempty I] [CharP (FractionRing A) p]
    (ht : ∀ z : I → A, ∑ i, (z i) ^ (p ^ e) * t i = 0 → ∀ i, z i = 0)
    (hd : degree (iterateFrobenius F p e) ≤ Fintype.card I) :
    ∃ h : A, h ≠ 0 ∧ ∀ x : A, ∃ z : I → A, ∑ i, (z i) ^ (p ^ e) * t i = h ^ (p ^ e) * x := by
  have hi := independent_fraction _ t ht
  have hle := degree_independent _ (fraction_finite p e hf) (fun i ↦ ι (t i)) hi
  exact clear p e hf t (span_of_independent (iterateFrobenius F p e)
    (fun i ↦ ι (t i)) hi (le_antisymm hle hd))

theorem divides_map {B : Type} [CommRing B] [Nontrivial B] (ψ : B →+* A) (hψ : ψ.Finite)
    (h : A) (hh : h ≠ 0) : ∃ b : B, b ≠ 0 ∧ h ∣ ψ b := by
  let := ψ.toAlgebra
  have hi : IsIntegral B h := hψ.to_isIntegral h
  exact hi.isAlgebraic.exists_ne_zero_dvd (mem_nonZeroDivisors_of_ne_zero hh)

end ScottishTwentyFive.Eventual.EqualChar
end
