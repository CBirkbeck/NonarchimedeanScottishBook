module

public import LocalPerfectoid.Shared.Counterexample
public import LocalPerfectoid.Shared.SpaCover

/-!
# Uniformity does not make perfectoidness local

A direct existential formulation using Tau Ceti's adic spectrum, rational
subsets and perfectoid Tate rings. All eight charts work for every choice
of a pair of definition. The missing p-th root is exhibited as well.
-/

@[expose] public section
namespace LocalPerfectoid

open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum
open Sparse

/-- For every prime p there is a nonzero complete Hausdorff uniform Tate domain
of characteristic p with a nonempty adic spectrum covered by eight perfectoid
rational localisations, such that Frobenius on the domain is not surjective.
The domain is not perfectoid at any prime. -/
theorem exists_uniform_locally_perfectoid_not_perfectoid (p : ℕ) (hp : p.Prime) :
    letI : Fact p.Prime := ⟨hp⟩
    ∃ (A : Type) (_r : CommRing A) (_d : IsDomain A) (_ch : CharP A p)
      (_us : UniformSpace A) (_a : IsUniformAddGroup A) (_i : IsTopologicalRing A)
      (_t : IsTateRing A) (_c : CompleteSpace A) (_s : T2Space A),
      IsUniform A ∧
      (∃ z : A, ¬ ∃ y : A, y ^ p = z) ∧
      (¬ ∃ q : ℕ, q.Prime ∧ IsPerfectoidTateRing q A) ∧
      (spa (powerBoundedSubring A)).Nonempty ∧
      ∃ (ι : Type) (_ : Fintype ι) (c : ι → RationalChart A),
        Fintype.card ι = 8 ∧
        (∀ (P : PairOfDefinition A) (i : ι), IsPerfectoidTateRing p ((c i).model P)) ∧
        spa (powerBoundedSubring A) =
          ⋃ i, rationalSubset (powerBoundedSubring A) (c i).nums (c i).den := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨K, _, _, _, _⟩ := exists_scalar_field p
  obtain ⟨F, _, _, _, _, A, ⟨M⟩⟩ := exists_model p K
  have := A.tate M.param
  have := A.complete
  have : CharP A.ring p := (A.ring.subtype.charP_iff A.ring.subtype_injective p).mpr inferInstance
  refine ⟨A.ring, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, A.uniform M.param,
    ⟨⟨A.Z.val 1, A.z_mem⟩, ?_⟩, ?_, ?_, CoverData.Index, inferInstance, M.data.chart,
    CoverData.card_index, ?_, ?_⟩
  · rintro ⟨y, hy⟩
    exact A.no_root M.gauss ⟨y, congrArg A.ring.subtype hy⟩
  · rintro ⟨q, hq, hperf⟩
    exact A.not_perfectoid M.param M.gauss ((perfectoid_prime_eq A.ring p hq).symm ▸ hperf)
  · exact Set.ne_empty_iff_nonempty.mp fun he =>
      (not_subsingleton_iff_nontrivial.mpr (inferInstance : Nontrivial A.ring))
        ((spa_eq_empty_iff_subsingleton _
          (isRingOfIntegralElements_powerBoundedSubring A.ring)).mp he)
  · rintro P (s|t|⟨s,t⟩)
    · exact M.perfectoid_innerP P s
    · exact M.perfectoid_innerQ P t
    · exact M.perfectoid_outer P s t
  · exact RationalChart.spa_eq_iUnion M.data.chart
      (fun _ _ _ v hv => M.data.cover v M.nil_unitW hv) _

/-- A closed, parameter-free form with the adic spectrum. -/
theorem counterexample : ExistsSpaExample.{0} 2 :=
  (uniform_locally_perfectoid 2).spa

end LocalPerfectoid
