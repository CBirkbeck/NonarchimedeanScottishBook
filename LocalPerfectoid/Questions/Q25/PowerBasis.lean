module

public import LocalPerfectoid.Questions.Q25.Riesz

/-! # Raising an almost orthogonal family to the residual prime

Coefficients in the base field admit approximate p-th roots. This prevents
new linear dependences among the p-th powers of sufficiently well separated
vectors, even in mixed characteristic. -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual
open Function TauCeti TauCeti.Huber TauCeti.Perfectoid IsUltrametricDist

variable {K L ι : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NontriviallyNormedField L] [IsUltrametricDist L] [NormedAlgebra K L]
    [Fintype ι] (p : ℕ) [hp : Fact p.Prime] [IsPerfectoidField p K]

/-- Simultaneously lift a finite sum of p-th powers modulo p. -/
theorem approximate_sum (b : ι → L) (hb : ∀ i, ‖b i‖ ≤ 1)
    (a : ι → K) (ha : ∀ i, ‖a i‖ ≤ 1) :
    ∃ c : ι → K, (∀ i, ‖a i‖ = 1 → ‖c i‖ = 1) ∧
      ‖(∑ i, a i • b i ^ p) - (∑ i, c i • b i) ^ p‖ ≤ ‖(p : L)‖ := by
  let A (i : ι) : powerBoundedSubring K := ⟨a i,
    mem_powerBoundedSubring.mpr (isPowerBounded_iff_norm_le_one.mpr (ha i))⟩
  let B (i : ι) : powerBoundedSubring L := ⟨b i,
    mem_powerBoundedSubring.mpr (isPowerBounded_iff_norm_le_one.mpr (hb i))⟩
  let u : powerBoundedSubring K →+* powerBoundedSubring L :=
    ((algebraMap K L).comp (powerBoundedSubring K).subtype).codRestrict _ fun x ↦
      mem_powerBoundedSubring.mpr ((mem_powerBoundedSubring.mp x.property).map_of_isTateRing
        (continuous_algebraMap K L).continuousAt)
  choose c hc using fun i ↦
    IsPerfectoidTateRing.exists_natCast_dvd_sub_pow (p := p) (A i)
  refine ⟨fun i ↦ (c i : K), ?_, ?_⟩
  · intro i hi
    have h : ‖a i - (c i : K) ^ p‖ < 1 :=
      (powerBoundedSubring.dvd_iff_norm_le.mp (hc i)).trans_lt
        (IsPerfectoidField.norm_natCast_lt_one p K)
    have hv : ‖(c i : K)‖ ≤ 1 :=
      isPowerBounded_iff_norm_le_one.mp (mem_powerBoundedSubring.mp (c i).property)
    refine hv.eq_or_lt.resolve_right fun hlt ↦ ?_
    have he := (norm_add_le_max (a i - (c i : K) ^ p) ((c i : K) ^ p)).trans_lt
      (max_lt h (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hlt hp.out.ne_zero))
    rw [sub_add_cancel, hi] at he
    exact lt_irrefl _ he
  let I := Ideal.span {(p : powerBoundedSubring L)}
  let q := Ideal.Quotient.mk I
  let Φ := Ideal.Quotient.powMk p (show (p : powerBoundedSubring L) ∈ I from
    Ideal.mem_span_singleton.mpr dvd_rfl)
  have he (i : ι) : q (u (A i) * B i ^ p) = Φ (u (c i) * B i) := by
    have ht := map_dvd u (hc i)
    rw [map_natCast, map_sub, map_pow] at ht
    rw [Ideal.Quotient.powMk_apply, mul_pow, map_mul, map_mul]
    exact congrArg (· * q (B i ^ p)) (Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ht))
  have hq : q (∑ i, u (A i) * B i ^ p) = q ((∑ i, u (c i) * B i) ^ p) := by
    have h' : q (∑ i, u (A i) * B i ^ p) = Φ (∑ i, u (c i) * B i) := by
      rw [map_sum, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ he i
    rw [h', Ideal.Quotient.powMk_apply]
  have hd := powerBoundedSubring.dvd_iff_norm_le.mp
    (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hq))
  change ‖(powerBoundedSubring L).subtype
    ((∑ i, u (A i) * B i ^ p) - (∑ i, u (c i) * B i) ^ p)‖ ≤ ‖(p : L)‖ at hd
  simp only [map_sub, map_sum, map_mul, map_pow] at hd
  simp only [Algebra.smul_def]
  exact hd

/-- The lower bound for the p-th powers on arbitrary coefficients is
the p-th power of the original bound, provided it exceeds the error. -/
theorem power_bound (b : ι → L) (hb : ∀ i, ‖b i‖ ≤ 1) (r : ℝ) (hr : 0 < r)
    (hrp : ‖(p : L)‖ < r ^ p)
    (hl : ∀ a : ι → K, ∀ i, r * ‖a i‖ ≤ ‖∑ j, a j • b j‖) (a : ι → K) (j : ι) :
    r ^ p * ‖a j‖ ≤ ‖∑ i, a i • b i ^ p‖ := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun i ↦ ‖a i‖)
    ⟨j, Finset.mem_univ _⟩
  apply (mul_le_mul_of_nonneg_left (hi j (Finset.mem_univ _)) (pow_pos hr p).le).trans
  by_cases hz : a i = 0
  · simp [hz]
  have hi' := norm_pos_iff.mpr hz
  let u (k : ι) := (a i)⁻¹ * a k
  have hu (k : ι) : ‖u k‖ ≤ 1 := by
    unfold u
    rw [norm_mul, norm_inv, inv_mul_le_iff₀ hi', mul_one]
    exact hi _ (Finset.mem_univ _)
  obtain ⟨c, hc, he⟩ := approximate_sum p b hb u hu
  have hc' := hc i (by unfold u; rw [inv_mul_cancel₀ hz, norm_one])
  have h := hl c i
  rw [hc', mul_one] at h
  have h' := pow_le_pow_left₀ hr.le h p
  rw [← norm_pow] at h'
  have he' : r ^ p ≤ ‖∑ k, u k • b k ^ p‖ := by
    by_contra! hsmall
    have hs := (norm_add_le_max (∑ k, u k • b k ^ p)
      (-((∑ k, u k • b k ^ p) - (∑ k, c k • b k) ^ p))).trans_lt
        (max_lt hsmall (by rw [norm_neg]; exact he.trans_lt hrp))
    rw [← sub_eq_add_neg, sub_sub_cancel] at hs
    exact hs.not_ge h'
  simp only [u, mul_smul, ← Finset.smul_sum] at he'
  rw [norm_smul, norm_inv, le_inv_mul_iff₀ hi', mul_comm] at he'
  exact he'

end ScottishTwentyFive.Eventual
end
