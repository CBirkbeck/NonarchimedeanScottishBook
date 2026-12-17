module

public import LocalPerfectoid.Questions.Q25.PowerFamily
public import TauCeti.RingTheory.Ideal.MinimalPrime.Finite
import TauCeti.RingTheory.Ideal.MinimalPrime.Basic

/-! # Simultaneous power-independence at the generic points -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.EqualChar

open Function TauCeti Generic

variable {D : Type} [CommRing D] [IsNoetherianRing D] [IsReduced D] {q : ℕ}

local instance prime (j : minimalPrimes D) : j.val.IsPrime := j.property.1.1

omit [IsReduced D] in
theorem separator (j : minimalPrimes D) :
    ∃ s : D, s ∉ j.val ∧ ∀ i : minimalPrimes D, i ≠ j → s ∈ i.val := by
  obtain ⟨s, hs, h⟩ := Ideal.exists_notMem_forall_le_of_mem_minimalPrimes ⊥
    (minimalPrimes.finite_of_isNoetherianRing D) j.property
  refine ⟨s, hs, fun i hi ↦ ?_⟩
  by_contra hn
  have hle := h i.val i.property.1.1 bot_le hn
  exact hi (Subtype.ext (le_antisymm (i.property.2 j.property.1 hle) hle))

omit [IsReduced D] [IsNoetherianRing D] in
theorem clear_one (hq : q ≠ 0) (j : minimalPrimes D) (x : L j) :
    ∃ a : D, ∃ b : L j, b ≠ 0 ∧ algebraMap D (L j) a = b ^ q * x := by
  obtain ⟨c, d, hd, rfl⟩ := IsFractionRing.div_surjective (D ⧸ j.val) x
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (c * d ^ (q - 1))
  let ι := algebraMap (D ⧸ j.val) (L j)
  have hn : ι d ≠ 0 := (IsLocalization.map_units (L j) ⟨d, hd⟩).ne_zero
  refine ⟨a, ι d, hn, ?_⟩
  change ι (Ideal.Quotient.mk j.val a) = ι d ^ q * (ι c / ι d)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq
  rw [ha, map_mul, map_pow, Nat.succ_sub_one, pow_succ, mul_assoc, mul_div_cancel₀ _ hn, mul_comm]

omit [IsReduced D] [IsNoetherianRing D] in
theorem vanishes (j : minimalPrimes D) (x : D) :
    algebraMap D (L j) x = 0 ↔ x ∈ j.val := by
  rw [IsScalarTower.algebraMap_apply D (D ⧸ j.val) (L j),
    map_eq_zero_iff _ (IsFractionRing.injective _ _)]
  exact Ideal.Quotient.eq_zero_iff_mem

omit [IsReduced D] in
theorem clear_all (hq : q ≠ 0) (x : ∀ j : minimalPrimes D, L j) :
    ∃ a : D, ∀ j : minimalPrimes D, ∃ b : L j, b ≠ 0 ∧ algebraMap D (L j) a = b ^ q * x j := by
  classical
  let := (minimalPrimes.finite_of_isNoetherianRing D).fintype
  choose s hs hs' using separator (D := D)
  choose a b hb ha using fun j ↦ clear_one hq j (x j)
  refine ⟨∑ i, s i ^ q * a i, fun j ↦ ⟨algebraMap D (L j) (s j) * b j,
    mul_ne_zero (mt (vanishes j _).mp (hs j)) (hb j), ?_⟩⟩
  rw [map_sum, Finset.sum_eq_single j]
  · rw [map_mul, map_pow, ha, mul_pow, mul_assoc]
  · intro i _ hi
    rw [map_mul, map_pow, (vanishes j _).mpr (hs' i j (Ne.symm hi)), zero_pow hq, zero_mul]
  · simp

variable {I : Type} [Fintype I]

theorem simultaneous (hq : q ≠ 0) (t : ∀ j : minimalPrimes D, Option I → L j)
    (h1 : ∀ j, t j none = 1) (hind : ∀ j, ∀ y : Option I → L j,
      ∑ i, (y i) ^ q * t j i = 0 → ∀ i, y i = 0) :
    ∃ v : Option I → D, v none = 1 ∧
      ∀ z : Option I → D, ∑ i, (z i) ^ q * v i = 0 → ∀ i, z i = 0 := by
  choose a ha using fun i : I ↦ clear_all hq (fun j ↦ t j (some i))
  let v (i : Option I) := i.elim 1 a
  have he (j : minimalPrimes D) (i : Option I) :
      ∃ b : L j, b ≠ 0 ∧ algebraMap D (L j) (v i) = b ^ q * t j i := by
    cases i with
    | none => exact ⟨1, one_ne_zero, by simp [v, h1]⟩
    | some i => exact ha i j
  refine ⟨v, rfl, fun z hz i ↦ ?_⟩
  apply Ideal.injective_pi_quotient_mk_minimalPrimes D
  funext j
  choose b hb h using he j
  have hsum := congrArg (algebraMap D (L j)) hz
  simp only [map_sum, map_mul, map_pow, h, map_zero] at hsum
  have hi := hind j (fun i ↦ algebraMap D (L j) (z i) * b i)
    (by simpa only [mul_pow, mul_assoc] using hsum) i
  change Ideal.Quotient.mk j.val (z i) = Ideal.Quotient.mk j.val 0
  rw [map_zero, Ideal.Quotient.eq_zero_iff_mem]
  exact (vanishes _ _).mp ((mul_eq_zero.mp hi).resolve_right (hb i))

end ScottishTwentyFive.Eventual.EqualChar
end
