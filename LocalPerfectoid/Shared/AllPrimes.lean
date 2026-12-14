module

public import LocalPerfectoid.Shared.Cover

/-!
# Excluding perfectoidness at every prime

In characteristic p the p-power iterates of an integer are constant.
Consequently a topologically nilpotent integer in a Hausdorff ring must
be zero. A prime witnessing perfectoidness would therefore have to be p.
-/

@[expose] public section

namespace LocalPerfectoid.Sparse

open TauCeti.Huber TauCeti.Perfectoid Filter Topology

universe u

/-- An integer which tends to zero under taking powers is zero in
a Hausdorff ring of prime characteristic. -/
theorem natCast_eq_zero_of_topologicallyNilpotent {A : Type*} [CommRing A]
    [TopologicalSpace A] [T2Space A] (p : ℕ) [Fact p.Prime] [CharP A p]
    {q : ℕ} (h : IsTopologicallyNilpotent (q : A)) : (q : A) = 0 := by
  have ht := h.comp (tendsto_pow_atTop_atTop_of_one_lt (Fact.out : p.Prime).one_lt)
  have hf (n : ℕ) : (q : A) ^ p ^ n = q := by
    rw [← iterateFrobenius_def, map_natCast]
  change Tendsto (fun n : ℕ ↦ (q : A) ^ p ^ n) atTop (𝓝 0) at ht
  simp only [hf] at ht
  exact tendsto_nhds_unique tendsto_const_nhds ht

/-- The perfectoid prime coincides with the positive characteristic. -/
theorem perfectoid_prime_eq (A : Type*) [CommRing A] [UniformSpace A]
    [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A]
    [CompleteSpace A] [T2Space A] (p : ℕ) [Fact p.Prime] [CharP A p]
    {q : ℕ} (hq : q.Prime) [IsPerfectoidTateRing q A] : p = q := by
  apply (Nat.prime_dvd_prime_iff_eq Fact.out hq).mp
  apply (CharP.cast_eq_zero_iff A p q).mp
  exact natCast_eq_zero_of_topologicallyNilpotent p
    (IsPerfectoidTateRing.isTopologicallyNilpotent_natCast q)

/-- A nonzero complete Hausdorff uniform Tate ring of characteristic p
with a finite cover by perfectoid rational localisations, which fails to
be perfectoid at every prime. -/
def ExistsCharExampleAllPrimes (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ (A : Type u) (_r : CommRing A) (_nt : Nontrivial A) (_ch : CharP A p)
    (_us : UniformSpace A) (_a : IsUniformAddGroup A) (_i : IsTopologicalRing A)
    (_t : IsTateRing A) (_c : CompleteSpace A) (_s : T2Space A),
    IsUniform A ∧ (¬ ∃ q : ℕ, q.Prime ∧ IsPerfectoidTateRing q A) ∧
      ∃ (P : PairOfDefinition A) (ι : Type) (_ : Fintype ι) (c : ι → RationalChart A),
        (∀ i, (c i).Perfectoid P p) ∧
        ∀ (Γ : Type u) [LinearOrderedCommMonoidWithZero Γ] [Nontrivial Γ] (v : Valuation A Γ),
          v.IsContinuous → ∃ i, (c i).Contains v

theorem ExistsCharExample.allPrimes {p : ℕ} [Fact p.Prime] (h : ExistsCharExample.{u} p) :
    ExistsCharExampleAllPrimes.{u} p := by
  obtain ⟨A, hr, hch, hus, ha, hi, ht, hc, hs, hu, hn, hcov⟩ := h
  have hnt : Nontrivial A := by
    refine ⟨1, 0, fun h10 ↦ ?_⟩
    apply (Fact.out : p.Prime).ne_one
    exact Nat.dvd_one.mp ((CharP.cast_eq_zero_iff A p 1).mp (by simpa using h10))
  refine ⟨A, hr, hnt, hch, hus, ha, hi, ht, hc, hs, hu, ?_, hcov⟩
  rintro ⟨q, hq, hp⟩
  exact hn ((perfectoid_prime_eq A p hq).symm ▸ hp)

end LocalPerfectoid.Sparse
