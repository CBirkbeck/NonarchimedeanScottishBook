module

public import LocalPerfectoid.Questions.Q20.TwentyImproved
public import LocalPerfectoid.Questions.Q20.SwanDivision
public import LocalPerfectoid.Questions.Q20.Geometric

/-! # Clearing a geometric fibre over a minimal prime

In a finite algebra over an absolutely integrally closed ring, elements have
scalar representatives modulo each prime. For a single geometric point over
a prime minimal over the conductor, Swan division in the target then gives
scalar representatives modulo the extended base prime, up to a denominator.
-/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordinary
open TauCeti

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
local notation "j" => algebraMap A B

section
variable [Module.Finite A B]
  (h : ∀ (K : Type) [Field K] [IsAlgClosed K] (f g : B →+* K),
    f.comp (algebraMap A B) = g.comp (algebraMap A B) → f = g)

include h in
/-- Containment between base primes forces containment on their preimages. -/
lemma comparable_primes {P Q : Ideal B} [Q.IsPrime]
    (he : P.comap j ≤ Q.comap j) : P ≤ Q := by
  let K := AlgebraicClosure Q.ResidueField
  let k := algebraMap Q.ResidueField K
  let f := k.comp (algebraMap B Q.ResidueField)
  have hf (x : B) : f x = 0 ↔ x ∈ Q := by
    rw [← Ideal.algebraMap_residueField_eq_zero]
    exact map_eq_zero_iff k k.injective
  let g := (Ideal.Quotient.mk P).comp j
  have hker : RingHom.ker g ≤ RingHom.ker (f.comp j) := by
    intro x hx
    change Ideal.Quotient.mk P (j x) = 0 at hx
    have hxP : j x ∈ P := Ideal.Quotient.eq_zero_iff_mem.mp hx
    exact (hf _).mpr (he hxP)
  obtain ⟨u, hu⟩ := g.exists_ringHom_comp_eq_of_isIntegral (f.comp j)
    (fun _ ↦ Algebra.IsIntegral.isIntegral (R := A) _) hker
  have hfg : f = u.comp (Ideal.Quotient.mk P) := h K _ _ hu.symm
  intro x hx
  rw [← hf, hfg, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]

include h in
/-- Clear only one scalar and use a power in the original conductor.
This avoids any assumption on localizing the Swan property. -/
lemma clear_subintegral (J : Ideal B) (q : Ideal A) [hq : q.IsPrime]
    (hmin : q ∈ (J.comap j).minimalPrimes)
    (P : Ideal B) [P.IsPrime] (hp : P.comap j = q)
    {y : B} (hy : y ∈ P) :
    ∃ t : A, t ∉ q ∧ ∃ n : ℕ, j t * y ^ n ∈ J := by
  by_contra! hn
  let S : Submonoid B := {
    carrier := {z | ∃ t : A, t ∉ q ∧ ∃ n : ℕ, j t * y ^ n = z}
    one_mem' := ⟨1, hq.one_notMem, 0, by simp⟩
    mul_mem' := by
      rintro _ _ ⟨a, ha, m, rfl⟩ ⟨b, hb, n, rfl⟩
      exact ⟨a * b, fun h ↦ (hq.mem_or_mem h).elim ha hb, m + n, by
        rw [map_mul, pow_add, mul_mul_mul_comm]⟩ }
  have hd : Disjoint (J : Set B) (S : Set B) := by
    rw [Set.disjoint_left]
    rintro _ hx ⟨t, ht, n, rfl⟩
    exact hn t ht n hx
  obtain ⟨Q, hQ, hJ, hdis⟩ := J.exists_le_prime_disjoint S hd
  rw [Set.disjoint_left] at hdis
  have hle : Q.comap j ≤ q := by
    intro x hx
    by_contra hx'
    exact hdis (show j x ∈ Q from hx) ⟨x, hx', 0, by simp⟩
  have hqQ : q ≤ Q.comap j := hmin.2 ⟨hQ.comap j, Ideal.comap_mono hJ⟩ hle
  have hpQ : P ≤ Q := comparable_primes h (hp.le.trans hqQ)
  exact hdis (hpQ hy) ⟨1, hq.one_notMem, 1, by simp⟩

include h in
lemma scalar_representative [IsAbsolutelyIntegrallyClosed A] (hs : SwanSeminormal B)
    (J : Ideal B) (hJ : ∀ x ∈ J, x ∈ (algebraMap A B).range) (q : Ideal A) [hq : q.IsPrime]
    (hmin : q ∈ (J.comap j).minimalPrimes) (b : B) :
    ∃ t : A, t ∉ q ∧ ∃ c a : A, a ∈ q ∧ ∃ z : B, j t * b = j c + j a * z := by
  obtain ⟨P, hJP, hP, hqP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral q J hmin.1.2
  obtain ⟨n, x, hx⟩ := Split.split_integral b (Algebra.IsIntegral.isIntegral (R := A) b)
  obtain ⟨i, _, hi⟩ := Ideal.IsPrime.prod_mem_iff (p := P) |>.mp (hx.symm ▸ P.zero_mem)
  let y := b - j (x i)
  have hy : y ∈ P := hi
  obtain ⟨t, ht, m, hm⟩ := clear_subintegral h J q hmin P hqP hy
  let d := m + 1
  have hd : 0 < d := Nat.succ_pos _
  have hz : (j t * y) ^ d ∈ J := by
    rw [mul_pow, pow_succ, pow_succ, mul_assoc, ← mul_assoc (j t)]
    exact J.mul_mem_left _ (J.mul_mem_right _ hm)
  obtain ⟨u, hu⟩ := hJ _ hz
  obtain ⟨a, ha⟩ := IsAbsolutelyIntegrallyClosed.exists_pow_nat_eq u
    (show 0 < 2 * d by omega)
  have hc : j a ^ (2 * d) = (j t * y) ^ d := by rw [← map_pow, ha, hu]
  have haq : a ∈ q := by
    rw [← hqP]
    exact hP.mem_of_pow_mem (2 * d) (by rw [hc]; exact hJP hz)
  have : IsReduced B := reduced_of_swan hs
  obtain ⟨e, he⟩ := pow_dvd_pow (j a) (show d + 1 ≤ 2 * d by omega)
  obtain ⟨z, hz', _⟩ := hs.divide hd (hc.symm.trans he)
  refine ⟨t, ht, t * x i, a, haq, z, ?_⟩
  rw [hz', map_mul]; unfold y; rw [mul_sub, add_sub_cancel]

end
end ScottishTwenty.Ordinary
end
