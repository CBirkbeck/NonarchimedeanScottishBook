module

public import LocalPerfectoid.Questions.Q25.PowerDomain

/-! # Uniform approximation by high powers -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.EqualChar

open Function TauCeti TauCeti.Huber TauCeti.Perfectoid

variable {K A : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    [IsDomain A] (hA : IsAffinoidAlgebra K A) (p : ℕ) [hp : Fact p.Prime]
    [CharP K p] [IsPerfectoidField p K] (f : A →ₐ[K] A) (hf : f.Finite) (hi : Injective f)

local notation "s" => supSeminorm K

include hf hi in
theorem domain_deep (H : Condition hA f p) (e : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, ∀ n ≥ m, ∀ x, s x ≤ 1 → ∃ z, s ((f ^ n) x - z ^ (p ^ e)) ≤ ε := by
  have : CharP A p := charP_of_injective_ringHom (algebraMap K A).injective p
  let δ := min ε 1
  have hδ : 0 < δ := lt_min hε zero_lt_one
  have hδ' : δ ≤ 1 := min_le_right _ _
  obtain ⟨m, hm⟩ := domain_uniform hA p f hf hi H hδ
  have hd (k : ℕ) (x : A) (hx : s x ≤ 1) :
      ∃ z, s ((f ^ (m * k)) x - z ^ (p ^ k)) ≤ δ := by
    induction k generalizing x with
    | zero =>
      exact ⟨x, by simpa only [Nat.mul_zero, pow_zero, AlgHom.one_apply, pow_one,
        sub_self, supSeminorm_zero] using hδ.le⟩
    | succ k ih =>
      obtain ⟨y, hy⟩ := hm x hx
      have hy' : s y ≤ 1 := by
        apply le_of_pow_le_pow_left₀ hp.out.ne_zero zero_le_one
        rw [one_pow, ← supSeminorm_pow _ hp.out.ne_zero]
        have h1 := hA.supSeminorm_add_le ((f ^ m) x) (-((f ^ m) x - y ^ p))
        rw [← sub_eq_add_neg, sub_sub_cancel, supSeminorm_neg] at h1
        exact h1.trans (max_le ((hA.supSeminorm_map_le hA _ _).trans hx) (hy.trans hδ'))
      obtain ⟨z, hz⟩ := ih y hy'
      let g := f ^ (m * k)
      have h1 := (hA.supSeminorm_map_le hA g _).trans hy
      rw [map_sub, map_pow] at h1
      have h2 : s ((g y) ^ p - (z ^ (p ^ k)) ^ p) ≤ δ := by
        rw [← sub_pow_char, supSeminorm_pow _ hp.out.ne_zero]
        exact (pow_le_of_le_one (supSeminorm_nonneg _) (hz.trans hδ') hp.out.ne_zero).trans hz
      refine ⟨z, ?_⟩
      rw [Nat.mul_succ, pow_add, pow_succ, pow_mul z]
      change s (g ((f ^ m) x) - (z ^ (p ^ k)) ^ p) ≤ δ
      rw [← sub_add_sub_cancel _ ((g y) ^ p) _]
      exact (hA.supSeminorm_add_le _ _).trans (max_le h1 h2)
  refine ⟨m * e, fun n hn x hx ↦ ?_⟩
  obtain ⟨z, hz⟩ := hd e ((f ^ (n - m * e)) x) ((hA.supSeminorm_map_le hA _ _).trans hx)
  refine ⟨z, ?_⟩
  change s (((f ^ (m * e)) * (f ^ (n - m * e))) x - z ^ (p ^ e)) ≤ δ at hz
  rw [← pow_add, Nat.add_sub_of_le hn] at hz
  exact hz.trans (min_le_left _ _)

end ScottishTwentyFive.Eventual.EqualChar
end
