module
public import LocalPerfectoid.Questions.Q25.DeepRoots
public import LocalPerfectoid.Questions.Q25.PowerGeneric

/-! # Descent of a p-th root from a bounded-degree relation -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Local

open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum Function

open Polynomial

variable (p : ℕ) [hp : Fact p.Prime]

theorem root_of_sum {L : Type} [Field L] [CharP L p] (N : ℕ) (c : Fin (N + 1) → L)
    (hc : ∃ i, c i ≠ 0) (a : L) (h : ∑ i, (c i) ^ (p ^ (N + 1)) * a ^ i.val = 0) :
    ∃ y : L, a = y ^ p := by
  let f := ∑ i, monomial i.val (c i)
  have hf : f ≠ 0 := by
    obtain ⟨i, hi⟩ := hc
    intro he
    apply hi
    have hh := congrArg (fun g : L[X] ↦ g.coeff i.val) he
    simpa [f, finsetSum_coeff, coeff_monomial, Finsupp.single_apply, Fin.val_inj] using hh
  let φ := iterateFrobenius L p (N + 1)
  let g := f * C f.leadingCoeff⁻¹
  have hg := monic_mul_leadingCoeff_inv hf
  have hd : (g.map φ).natDegree ≤ N := by
    rw [natDegree_map_eq_of_injective φ.injective]
    apply (natDegree_mul_C_le _ _).trans
    exact natDegree_sum_le_of_forall_le _ _ fun i _ ↦
      (natDegree_monomial_le _).trans (Nat.le_of_lt_succ i.isLt)
  have h0 : (g.map φ).eval a = 0 := by
    have h1 : (f.map φ).eval a = 0 := by
      rw [eval_map]
      simpa only [f, eval₂_finsetSum, eval₂_monomial, φ, iterateFrobenius_def] using h
    rw [show g = _ from rfl, Polynomial.map_mul, eval_mul, h1, zero_mul]
  have hco (i : ℕ) : ∃ y, (g.map φ).coeff i = y ^ (p ^ ((g.map φ).natDegree + 1)) := by
    refine ⟨(g.coeff i) ^ (p ^ (N - (g.map φ).natDegree)), ?_⟩
    rw [coeff_map, ← pow_mul, ← pow_add, show N - (g.map φ).natDegree + ((g.map φ).natDegree + 1) =
      N + 1 by omega]
    rfl
  simpa only [pow_one] using deep_root p _ (hg.map φ) a h0 1 hco

variable {D : Type} [CommRing D] [CharP D p]

local instance prime (q : minimalPrimes D) : q.val.IsPrime := q.property.1.1

theorem root_of_relation (q : minimalPrimes D) (a : D)
    {k : Type} [Field k] (ψ : D →+* k) (hψ : ∀ x, ψ x = 0 ↔ x ∈ q.val)
    (N : ℕ) (c : Fin (N + 1) → D) (hc : ∃ i, c i ∉ q.val)
    (b : k) (hb : b ^ (p ^ (N + 1)) = ψ a) (h : ∑ i, ψ (c i) * b ^ i.val = 0) :
    ∃ y : Generic.L q, algebraMap D (Generic.L q) a = y ^ p := by
  have : CharP k p := (CharP.charP_iff_prime_eq_zero hp.out).mpr
    (by rw [← map_natCast ψ, CharP.cast_eq_zero D p, map_zero])
  let ι := algebraMap D (Generic.L q)
  have : CharP (Generic.L q) p := (CharP.charP_iff_prime_eq_zero hp.out).mpr
    (by rw [← map_natCast ι, CharP.cast_eq_zero D p, map_zero])
  apply root_of_sum p N (fun i ↦ ι (c i)) ?_
  · have hz : ψ (∑ i, (c i) ^ (p ^ (N + 1)) * a ^ i.val) = 0 := by
      have he := congrArg (iterateFrobenius k p (N + 1)) h
      simp only [map_sum, map_mul, map_pow, map_zero] at he
      rw [show (iterateFrobenius k p (N + 1)) b = ψ a from hb] at he
      simpa only [map_sum, map_mul, map_pow, iterateFrobenius_def] using he
    have hv := (EqualChar.vanishes q _).mpr ((hψ _).mp hz)
    simpa only [map_sum, map_mul, map_pow, ι] using hv
  · obtain ⟨i, hi⟩ := hc
    exact ⟨i, mt (EqualChar.vanishes q _).mp hi⟩

end ScottishTwentyFive.Eventual.Local
end
