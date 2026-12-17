module

public import LocalPerfectoid.Questions.Q25.PowerDegree
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.Localization.Integer

/-! # Power bases, normalized at the constant coefficient -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.EqualChar

open Function TauCeti Module

variable {I K L : Type} [Fintype I] [Field K] [Field L]
    (φ : K →+* L)

theorem degree_span (t : I → L)
    (ht : ∀ x : L, ∃ y : I → K, ∑ i, φ (y i) * t i = x) :
    φ.Finite ∧ degree φ ≤ Fintype.card I := by
  let := φ.toAlgebra
  have hs : Submodule.span K (Set.range t) = ⊤ := by
    refine top_unique fun x _ ↦ (Submodule.mem_span_range_iff_exists_fun K).mpr ?_
    exact ht x
  exact ⟨Module.finite_def.mpr (hs ▸ Submodule.fg_span (Set.finite_range t)),
    finrank_le_of_span_eq_top hs⟩

theorem degree_independent (hf : φ.Finite) (t : I → L)
    (ht : ∀ y : I → K, ∑ i, φ (y i) * t i = 0 → ∀ i, y i = 0) :
    Fintype.card I ≤ degree φ := by
  let := φ.toAlgebra
  have : Module.Finite K L := hf
  have hli : LinearIndependent K t := Fintype.linearIndependent_iff.mpr ht
  exact hli.fintype_card_le_finrank

theorem span_of_independent [Nonempty I] (t : I → L)
    (ht : ∀ y : I → K, ∑ i, φ (y i) * t i = 0 → ∀ i, y i = 0)
    (hd : Fintype.card I = degree φ) :
    ∀ x : L, ∃ y : I → K, ∑ i, φ (y i) * t i = x := by
  let := φ.toAlgebra
  have hli : LinearIndependent K t := Fintype.linearIndependent_iff.mpr ht
  have hs := hli.span_eq_top_of_card_eq_finrank hd
  intro x
  exact (Submodule.mem_span_range_iff_exists_fun K).mp (hs.ge (Submodule.mem_top (x := x)))

/-- Choose independent vectors starting with 1. -/
theorem choose_independent (i : I) (hd : Fintype.card I ≤ degree φ) :
    ∃ t : I → L, t i = 1 ∧ ∀ y : I → K, ∑ j, φ (y j) * t j = 0 → ∀ j, y j = 0 := by
  classical
  let := φ.toAlgebra
  have : Nonempty I := ⟨i⟩
  have : Module.Finite K L := Module.finite_of_finrank_pos (Fintype.card_pos.trans_le hd)
  let j := (Fintype.equivFin I).toEmbedding.trans (Fin.castLEEmb hd)
  let b := Module.finBasis K L
  let v := fun a ↦ b (j a)
  have hli : LinearIndependent K v := b.linearIndependent.comp j j.injective
  have hv : v i ≠ 0 := hli.ne_zero _
  refine ⟨fun a ↦ v a / v i, div_self hv, fun y hy ↦ ?_⟩
  apply (Fintype.linearIndependent_iff.mp hli y)
  have h := congrArg (fun z ↦ z * v i) hy
  simpa only [Algebra.smul_def, RingHom.algebraMap_toAlgebra, Finset.sum_mul, mul_assoc,
    div_mul_cancel₀ _ hv, zero_mul] using h

variable {A : Type} [CommRing A] [IsDomain A] (q : ℕ)
local notation "F" => FractionRing A
local notation "ι" => algebraMap A (FractionRing A)

/-- Clear denominators of all coefficients of a relation at once. -/
theorem independent_fraction (t : I → A)
    (ht : ∀ y : I → A, ∑ i, (y i) ^ q * t i = 0 → ∀ i, y i = 0) :
    ∀ y : I → F, ∑ i, (y i) ^ q * ι (t i) = 0 → ∀ i, y i = 0 := by
  intro y hy
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors A) y
  choose a ha using hb
  have he (i : I) : ι (a i) = ι b * y i := (ha i).trans (Algebra.smul_def _ _)
  have hz : ∑ i, (a i) ^ q * t i = 0 := by
    apply IsFractionRing.injective A F
    simpa only [map_zero, map_sum, map_mul, map_pow, he, mul_pow, mul_assoc, Finset.mul_sum,
      mul_zero]
      using congrArg (fun z ↦ (ι b) ^ q * z) hy
  have hn : ι b ≠ 0 := (IsLocalization.map_units F b).ne_zero
  intro i
  apply mul_left_cancel₀ hn
  rw [← he, ht _ hz i, map_zero, mul_zero]

theorem span_fraction (hq : q ≠ 0) (t : I → A)
    (ht : ∀ x : A, ∃ y : I → A, ∑ i, (y i) ^ q * t i = x) :
    ∀ x : F, ∃ y : I → F, ∑ i, (y i) ^ q * ι (t i) = x := by
  intro x
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A) x
  obtain ⟨y, hy⟩ := ht (a * b ^ (q - 1))
  have hne : ι b ≠ 0 := (IsLocalization.map_units F ⟨b, hb⟩).ne_zero
  refine ⟨fun i ↦ ι (y i) / ι b, ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero q hne)
  rw [Finset.mul_sum]
  simp only [div_pow, ← mul_assoc, mul_div_cancel₀ _ (pow_ne_zero q hne)]
  rw [show ∑ i, ι (y i) ^ q * ι (t i) = ι a * ι b ^ (q - 1) by
    simpa only [map_sum, map_pow, map_mul] using congrArg (ι) hy]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq
  rw [Nat.succ_sub_one, pow_succ, mul_assoc, mul_div_cancel₀ _ hne, mul_comm]

end ScottishTwentyFive.Eventual.EqualChar
end
