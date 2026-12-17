module

public import LocalPerfectoid.Questions.Q20.FullContent
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.Algebra.Module.Projective

/-! # Reduced fibres over minimal primes of principal ideals -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Content

open TensorProduct
variable {S T : Type} [CommRing S] [CommRing T] [Algebra S T]
    {q : Ideal S} [hq : q.IsPrime] {d : S}

/-- Clear a denominator in the radical identity at a minimal prime. -/
private lemma clear (h : q ∈ (Ideal.span {d}).minimalPrimes) (a : S) (ha : a ∈ q) :
    ∃ s ∉ q, s * a ∈ (Ideal.span {d}).radical := by
  let L := Localization.AtPrime q
  have hm : algebraMap S L a ∈ ((Ideal.span {d}).map (algebraMap S L)).radical := by
    rw [IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes L q _ h]
    exact Ideal.mem_map_of_mem _ ha
  obtain ⟨n, hn⟩ := hm
  rw [← map_pow, IsLocalization.algebraMap_mem_map_algebraMap_iff q.primeCompl L] at hn
  obtain ⟨s, hs, hsa⟩ := hn
  refine ⟨s, hs, n + 1, ?_⟩
  rw [mul_pow, pow_succ, pow_succ]
  convert (Ideal.span {d}).mul_mem_left (s ^ n * a) hsa using 1
  ac_rfl

private lemma clear_sum {ι : Type} (b : ι → T) (c : ι → S)
    (h : q ∈ (Ideal.span {d}).minimalPrimes) (hc : ∀ i, c i ∈ q) (s : Finset ι) :
    ∃ r ∉ q, r • ∑ i ∈ s, c i • b i ∈ (Ideal.span {algebraMap S T d}).radical := by
  classical
  let J := (Ideal.span {algebraMap S T d}).radical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, hq.one_notMem, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨r, hr, hm⟩ := ih
    obtain ⟨t, ht, htc⟩ := clear h _ (hc i)
    have hm' : t • (c i • b i) ∈ J := by
      rw [← mul_smul, Algebra.smul_def]
      apply J.mul_mem_right
      obtain ⟨n, hn⟩ := htc
      refine ⟨n, Ideal.mem_span_singleton.mpr ?_⟩
      rw [← map_pow]
      exact map_dvd _ (Ideal.mem_span_singleton.mp hn)
    refine ⟨t * r, q.primeCompl.mul_mem ht hr, ?_⟩
    rw [Finset.sum_insert hi, smul_add, mul_smul, mul_smul, smul_comm t r]
    rw [Algebra.smul_def r, Algebra.smul_def t]
    rw [Algebra.smul_def t] at hm' ⊢
    exact J.add_mem (J.mul_mem_left _ hm') (J.mul_mem_left _ hm)

private lemma tmul_zero_iff [Module.Projective S T] (x : T) :
    (1 : q.ResidueField) ⊗ₜ[S] x = 0 ↔ ∀ l : T →ₗ[S] S, l x ∈ q := by
  constructor
  · intro h f
    let l := (Algebra.linearMap S q.ResidueField).comp f
    have he := congrArg (l.liftBaseChange q.ResidueField) h
    rw [LinearMap.liftBaseChange_tmul, one_smul, map_zero] at he
    exact Ideal.algebraMap_residueField_eq_zero.mp he
  intro h
  obtain ⟨j, hj⟩ := (Module.projective_def (R := S) (P := T)).mp inferInstance
  have he : (∑ i ∈ (j x).support, (j x) i • i) = x := hj x
  conv_lhs => rhs; rw [← he]
  rw [TensorProduct.tmul_sum]
  apply Finset.sum_eq_zero
  intro i _
  have hi : algebraMap S q.ResidueField ((j x) i) = 0 :=
    Ideal.algebraMap_residueField_eq_zero.mpr (h ((Finsupp.lapply i).comp j))
  rw [tmul_smul, smul_tmul', ← Algebra.algebraMap_eq_smul_one, hi, zero_tmul]

/-- A projective algebra satisfying principal radical descent has reduced
fibre at every prime minimal over a principal ideal. -/
theorem Full.reduced_fiber [Module.Projective S T]
    (H : Full S T) (h : q ∈ (Ideal.span {d}).minimalPrimes) : IsReduced (q.Fiber T) := by
  classical
  obtain ⟨j, hj⟩ := (Module.projective_def (R := S) (P := T)).mp inferInstance
  constructor
  intro x hx
  obtain ⟨a, ha, v, hv⟩ := Ideal.Fiber.exists_smul_eq_one_tmul q x
  have hn := hx.smul a
  rw [hv] at hn
  obtain ⟨n, hn⟩ := hn
  rw [Algebra.TensorProduct.tmul_pow, one_pow, tmul_zero_iff] at hn
  have hc (i : T) : (j (v ^ n)) i ∈ q := hn ((Finsupp.lapply i).comp j)
  obtain ⟨s, hs, hv'⟩ := clear_sum id (j (v ^ n)) h hc (j (v ^ n)).support
  have he : (∑ i ∈ (j (v ^ n)).support, (j (v ^ n)) i • id i) = v ^ n := hj _
  rw [he] at hv'
  have hv'' : s • v ∈ (Ideal.span {algebraMap S T d}).radical := by
    apply Ideal.mem_radical_of_pow_mem (m := n + 1)
    rw [Algebra.smul_def, mul_pow, pow_succ, pow_succ]
    rw [Algebra.smul_def] at hv'
    convert (Ideal.span {algebraMap S T d}).radical.mul_mem_left
      ((algebraMap S T s) ^ n * v) hv' using 1
    ac_rfl
  have hz : a • x = 0 := by
    rw [hv, tmul_zero_iff]
    intro i
    have hmem := H q i d (h.1.2 (Ideal.mem_span_singleton_self _)) _ hv''
    rw [map_smul, smul_eq_mul] at hmem
    exact (hq.mem_or_mem hmem).resolve_left hs
  rw [← algebraMap_smul q.ResidueField a x] at hz
  exact (smul_eq_zero.mp hz).resolve_left (mt Ideal.algebraMap_residueField_eq_zero.mp ha)

end ScottishTwenty.Content
end
