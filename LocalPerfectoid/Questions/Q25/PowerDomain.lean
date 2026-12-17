module

public import LocalPerfectoid.Questions.Q25.PowerCompare

/-! # The bounded test on arbitrary strict affinoid domains in characteristic p -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.EqualChar

open Function TauCeti TauCeti.Huber TauCeti.Perfectoid

variable {K A : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    [IsDomain A] (hA : IsAffinoidAlgebra K A) (p : ℕ) [hp : Fact p.Prime]
    [CharP K p] [IsPerfectoidField p K]

include hA in
/-- A common denominator with regular reduction and the full number of
power coordinates, for every depth, without any distinguished-presentation
hypothesis. -/
theorem coordinates (e : ℕ) : HasCoordinates A (p ^ e) := by
  have := (isPerfectoidField_iff_perfectRing (K := K) (p := p)).mp
    (inferInstance : IsPerfectoidField p K)
  have : CharP A p := charP_of_injective_ringHom (algebraMap K A).injective p
  have : CharP (FractionRing A) p := charP_of_injective_ringHom (IsFractionRing.injective A _) p
  obtain ⟨I, hI, hd, t, ht, hi⟩ := comparison hA p e
  refine ⟨I, hI, t, ht, hi, ?_⟩
  have hind (z : Option I → A) (hz : ∑ i, (z i) ^ (p ^ e) * (t i : A) = 0) (i : Option I) :
      z i = 0 := by
    have hle := orthogonal hA (pow_ne_zero e hp.out.ne_zero) t hi z i
    rw [hz, supSeminorm_zero] at hle
    exact eq_zero_of_pow_eq_zero
      (hA.supSeminorm_eq_zero_iff.mp (le_antisymm hle (supSeminorm_nonneg _))).eq_zero
  obtain ⟨a, ha, ha'⟩ := denominator p e (finite p e hA) (fun i ↦ (t i : A)) hind hd
  obtain ⟨n, g, hj, hf⟩ := hA.exists_finite_injective
  obtain ⟨h, hr, b, hb⟩ := regular_multiple hA g hj hf ha
  refine ⟨h, hr, fun x ↦ ?_⟩
  rw [hb, mul_pow, mul_assoc]
  exact ha' _

variable (f : A →ₐ[K] A) (hf : f.Finite) (hi : Injective f)

include hf hi in
theorem domain_uniform (H : Condition hA f p) {δ : ℝ} (hδ : 0 < δ) :
    ∃ m : ℕ, ∀ x, supSeminorm K x ≤ 1 → ∃ z, supSeminorm K ((f ^ m) x - z ^ p) ≤ δ :=
  uniform_of_basis hA f hf hi p H (coordinates hA p) hδ

include hf hi in
theorem domain_iff : AffinoidLimit f.toRingHom p ↔ Condition hA f p :=
  affinoid_iff_of_basis hA f hf hi p (coordinates hA p)

end ScottishTwentyFive.Eventual.EqualChar
end
