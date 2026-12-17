module

public import LocalPerfectoid.Questions.Q25.PowerTate
public import TauCeti.RingTheory.Affinoid.MaximumModulus

/-! # Comparing the power degrees on the two generic fibres of the disc -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.EqualChar

open Function TauCeti TauCeti.Huber TauCeti.MvPowerSeries
open _root_.MvPowerSeries

variable (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (p : ℕ) [hp : Fact p.Prime] [CharP K p] [PerfectRing K p] (e n : ℕ)

local notation "T" => Disc.Tate (Fin n) K
local notation "D" => CanonicalReduction (Disc.Tate (Fin n) K)
local notation "I" => Fin n → Fin (p ^ e)
local notation "r" => Ideal.Quotient.mk (topologicallyNilpotentIdeal (Disc.Tate (Fin n) K))

theorem residual_monomials :
    ∃ t : I → D, (∀ x : D, ∃ y : I → D, ∑ i, (y i) ^ (p ^ e) * t i = x) ∧
      ∀ z : I → D, ∑ i, (z i) ^ (p ^ e) * t i = 0 → ∀ i, z i = 0 := by
  have hT : IsAffinoidAlgebra K T := isAffinoidAlgebra_tate
  have hpw (x : T) (hx : ‖x‖ ≤ 1) : x ∈ powerBoundedSubring T :=
    mem_powerBoundedSubring.mpr
      (hT.isPowerBounded_iff_supSeminorm_le_one.mpr (by rw [supSeminorm_eq_norm]; exact hx))
  have hzero (x : powerBoundedSubring T) : r x = 0 ↔ ‖(x : T)‖ < 1 := by
    rw [Ideal.Quotient.eq_zero_iff_mem,
      hT.mem_topologicallyNilpotentIdeal_iff_supSeminorm_lt_one, supSeminorm_eq_norm]
  obtain ⟨b, hb, hspan, hind⟩ := monomials K p e n
  let v (i : I) : powerBoundedSubring T := ⟨b i, hpw _ (hb i).le⟩
  have hne := pow_ne_zero e hp.out.ne_zero
  refine ⟨fun i ↦ r (v i), ?_, ?_⟩
  · intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, hy⟩ := hspan a
    have hm (i : I) : ‖y i‖ ≤ 1 := by
      have hl := hind y i
      rw [hy, ← supSeminorm_eq_norm (a : T)] at hl
      apply le_of_pow_le_pow_left₀ hne zero_le_one
      rw [one_pow]
      exact hl.trans (hT.isPowerBounded_iff_supSeminorm_le_one.mp
        (mem_powerBoundedSubring.mp a.property))
    let w (i : I) : powerBoundedSubring T := ⟨y i, hpw _ (hm i)⟩
    have he : ∑ i, (w i) ^ (p ^ e) * v i = a := by
      apply (powerBoundedSubring T).subtype_injective
      simp only [map_sum, map_mul, map_pow]
      exact hy
    exact ⟨fun i ↦ r (w i), by simpa only [map_sum, map_mul, map_pow] using congrArg r he⟩
  · intro z hz
    choose a ha using fun i ↦ Ideal.Quotient.mk_surjective (z i)
    have h : r (∑ i, (a i) ^ (p ^ e) * v i) = 0 := by
      simpa only [map_sum, map_mul, map_pow, ha] using hz
    have hlt := (hzero _).mp h
    change ‖(powerBoundedSubring T).subtype (∑ i, (a i) ^ (p ^ e) * v i)‖ < 1 at hlt
    simp only [map_sum, map_mul, map_pow] at hlt
    intro i
    rw [← ha, hzero]
    by_contra! hge
    exact (one_le_pow₀ hge (n := p ^ e)).not_gt ((hind (fun j ↦ a j) i).trans_lt hlt)

theorem tate_domain : IsDomain D := by
  have hT : IsAffinoidAlgebra K T := isAffinoidAlgebra_tate
  exact hT.isDomain_canonicalReduction_iff.mpr
    (fun x y ↦ by simp only [supSeminorm_eq_norm, norm_mul])

omit [CompleteSpace K] in
theorem tate_degree [CharP (FractionRing (Disc.Tate (Fin n) K)) p] :
    degree (iterateFrobenius (FractionRing T) p e) ≤ Fintype.card I := by
  obtain ⟨b, _, hs, _⟩ := monomials K p e n
  exact (degree_span _ (fun i ↦ algebraMap T (FractionRing T) (b i))
    (span_fraction _ (pow_ne_zero e hp.out.ne_zero) b hs)).2

theorem residual_degree [IsDomain (CanonicalReduction (Disc.Tate (Fin n) K))]
    [CharP (FractionRing (CanonicalReduction (Disc.Tate (Fin n) K))) p] :
    Fintype.card I ≤ degree (iterateFrobenius (FractionRing D) p e) := by
  obtain ⟨t, hs, hi⟩ := residual_monomials K p e n
  have hf := (degree_span (iterateFrobenius (FractionRing D) p e)
    (fun i ↦ algebraMap D (FractionRing D) (t i))
    (span_fraction _ (pow_ne_zero e hp.out.ne_zero) t hs)).1
  exact degree_independent _ hf (fun i ↦ algebraMap D (FractionRing D) (t i))
    (independent_fraction _ t hi)

end ScottishTwentyFive.Eventual.EqualChar
end
