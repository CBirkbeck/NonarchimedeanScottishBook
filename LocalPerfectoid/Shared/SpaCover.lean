module

public import LocalPerfectoid.Shared.AllPrimes
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.RationalSubset.Basic
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Emptiness

/-!
# A finite rational cover of the adic spectrum

The continuous-valuation criterion gives an equality of subsets of Tau Ceti's
valuation spectrum. For a complete Hausdorff ring failing perfectoidness
the adic spectrum is nonempty. The failure in characteristic p also excludes
perfectoidness at every other prime.
-/

@[expose] public section

namespace LocalPerfectoid.Sparse

open TauCeti TauCeti.ValuationSpectrum TauCeti.Huber TauCeti.Perfectoid
open Filter Topology

universe u

theorem RationalChart.spa_eq_iUnion {A : Type u} [CommRing A] [TopologicalSpace A]
    {ι : Type*} (c : ι → RationalChart A)
    (h : ∀ (Γ : Type u) [LinearOrderedCommMonoidWithZero Γ] [Nontrivial Γ]
      (v : Valuation A Γ), v.IsContinuous → ∃ i, (c i).Contains v)
    (Aplus : Subring A) :
    spa Aplus = ⋃ i, rationalSubset Aplus (c i).nums (c i).den := by
  refine Set.Subset.antisymm ?_ (Set.iUnion_subset fun i =>
    rationalSubset_subset_spa Aplus (c i).nums (c i).den)
  intro v hv
  have hc := (isContinuous_def v).mp ((mem_spa_iff Aplus v).mp hv).1
  obtain ⟨i, hn, ht⟩ := h _ v.valuation hc
  refine Set.mem_iUnion.mpr ⟨i, (mem_rationalSubset_iff _ _ _ _).mpr
    ⟨hv, fun t hmem => (valuation_le_iff _ _ _).mp (ht t hmem), ?_⟩⟩
  intro hz
  have he := (valuation_le_iff v (c i).den 0).mpr hz
  rw [map_zero] at he
  exact hn (le_antisymm he zero_le)

/-- A nonempty adic spectrum covered by finitely many rational domains.
Each completed rational localisation is perfectoid at p, while the ambient
complete Hausdorff uniform Tate ring is not perfectoid at any prime. -/
def ExistsSpaExample (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ (A : Type u) (_r : CommRing A) (_nt : Nontrivial A) (_ch : CharP A p)
    (_us : UniformSpace A) (_a : IsUniformAddGroup A) (_i : IsTopologicalRing A)
    (_t : IsTateRing A) (_c : CompleteSpace A) (_s : T2Space A),
    IsUniform A ∧ (¬ ∃ q : ℕ, q.Prime ∧ IsPerfectoidTateRing q A) ∧
      (spa (powerBoundedSubring A)).Nonempty ∧
      ∃ (P : PairOfDefinition A) (ι : Type) (_ : Fintype ι) (c : ι → RationalChart A),
        (∀ i, (c i).Perfectoid P p) ∧
        spa (powerBoundedSubring A) =
          ⋃ i, rationalSubset (powerBoundedSubring A) (c i).nums (c i).den

theorem ExistsCharExampleAllPrimes.spa {p : ℕ} [Fact p.Prime]
    (h : ExistsCharExampleAllPrimes.{u} p) : ExistsSpaExample.{u} p := by
  obtain ⟨A, hr, hnt, hch, hus, ha, hi, ht, hc, hs, hu, hn, P, ι, hf, c, hp, hv⟩ := h
  refine ⟨A, hr, hnt, hch, hus, ha, hi, ht, hc, hs, hu, hn, ?_, P, ι, hf, c, hp,
    RationalChart.spa_eq_iUnion c hv _⟩
  exact Set.ne_empty_iff_nonempty.mp fun he =>
    (not_subsingleton_iff_nontrivial.mpr hnt) ((spa_eq_empty_iff_subsingleton _
      (isRingOfIntegralElements_powerBoundedSubring A)).mp he)

theorem ExistsCharExample.spa {p : ℕ} [Fact p.Prime] (h : ExistsCharExample.{u} p) :
    ExistsSpaExample.{u} p :=
  h.allPrimes.spa

end LocalPerfectoid.Sparse

