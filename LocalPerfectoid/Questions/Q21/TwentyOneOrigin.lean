module
public import LocalPerfectoid.Questions.Q21.TwentyOneAtlas
public import LocalPerfectoid.Questions.Q21.TwentyOneFullPlus
public import LocalPerfectoid.Questions.Q21.TwentyOneQuestion
public import LocalPerfectoid.Questions.Q21.TwentyOneEmbedding
public import LocalPerfectoid.Questions.Q21.TwentyOneIntegral
public import LocalPerfectoid.Questions.Q21.TwentyOneBaseChange
public import LocalPerfectoid.Questions.Q21.TwentyOneBasis
public import LocalPerfectoid.Questions.Q21.TwentyOneUniform
public import LocalPerfectoid.Questions.Q21.TwentyOneLocal
public import LocalPerfectoid.Questions.Q21.TwentyOneAnalytic
public import LocalPerfectoid.Shared.TameModel

/-! # A completed tower of finite étale affinoid algebras for Problem 21 -/

@[expose] public section
noncomputable section

open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum Topology
open ScottishBookQuestions ScottishTwentyOne ScottishTwentyOne.Gauss

namespace ScottishTwentyOne.Gauss
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    (p : ℕ) (c : K) [hp : Fact p.Prime] [hc : Fact (‖c‖ < 1)]

theorem transition_scalar (i : ℕ) (a : K) :
    incl p c i (i + 1) (Nat.le_succ i) (algebraMap K (D p c i) a) =
      algebraMap K (D p c (i + 1)) a := by
  rw [IsScalarTower.algebraMap_apply K (L p c i) (D p c i),
      IsScalarTower.algebraMap_apply K (L p c (i + 1)) (D p c (i + 1))]
  exact change_of p (first p c i) (first p c (i + 1))
    (Subring.inclusion (L_mono p c (Nat.le_succ i))) rfl (algebraMap K (L p c i) a)

variable [CompleteSpace K]

theorem origin_obstructed : ObstructedPoint (A p c) := by
  let f := branchTangent p _ (origin p c) (origin_Z p c 0) hp.out.pos
  have hf : Continuous f := continuous_branchTangent p _ (origin p c) (origin_Z p c 0)
    hp.out.pos (continuous_origin p c)
  let e := (TrivSqZeroExt.fstHom K K K).toRingHom.comp f
  have he : Continuous e := TrivSqZeroExt.continuous_fst.comp hf
  have hb : ∀ ⦃a⦄, a ∈ powerBoundedSubring (A p c) → IsPowerBounded a :=
    fun _ ha ↦ mem_powerBoundedSubring.mp ha
  have ht : (f (parameter p (Z p c 0))).snd ≠ 0 := by
    unfold f
    rw [branchTangent_parameter, TrivSqZeroExt.snd_inr]
    exact one_ne_zero
  refine ⟨ScottishThirty.point hb e he, ?_⟩
  intro P q hx l hl F _ _ _ _ _ _ _ _ u
  exact no_local_factor hb e he f hf (fun _ ↦ rfl) _ ht q hx l u

theorem not_at_any_prime : ¬ ∃ q : ℕ, q.Prime ∧ IsPerfectoidTateRing q (A p c) := by
  rintro ⟨q, hq, hperf⟩
  have : Fact q.Prime := ⟨hq⟩
  let f := branchTangent p _ (origin p c) (origin_Z p c 0) hp.out.pos
  have hf : Continuous f := continuous_branchTangent p _ (origin p c) (origin_Z p c 0)
    hp.out.pos (continuous_origin p c)
  have h := derivation_vanishes q f (TrivSqZeroExt.continuous_fst.comp hf)
    (TrivSqZeroExt.continuous_snd.comp hf) (parameter p (Z p c 0))
  unfold f at h
  rw [branchTangent_parameter, TrivSqZeroExt.snd_inr] at h
  exact one_ne_zero h

theorem ramified_char [CharP K p] : CharP (A p c) p := by
  let f := branchTangent p _ (origin p c) (origin_Z p c 0) hp.out.pos
  have : Nontrivial (A p c) := f.domain_nontrivial
  exact (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
    rw [← map_natCast (algebraMap (B p c) (A p c)), CharP.cast_eq_zero (B p c) p, map_zero])

/-- Arbitrary open affinoid perfectoid models are excluded for the
presentation-limit presheaf. This requires no sheafiness at the limit. -/
theorem no_perfectoid_atlas [CharP K p] (P : PairOfDefinition (A p c))
    (hP : P.ringOfDefinition ≤ (Pair.powerBounded (A p c)).plus) :
    ¬ LocalPerfectoid.Fibres.PerfectoidAtlas
      (presentationLimitPreAdicSpace P (Pair.powerBounded (A p c)).plus
        (Pair.powerBounded (A p c)).isRingOfIntegralElements.isPowerBounded_of_mem hP) := by
  have := ramified_char p c
  exact (origin_obstructed p c).no_atlas p P hP

end ScottishTwentyOne.Gauss
