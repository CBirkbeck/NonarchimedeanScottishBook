module

public import LocalPerfectoid.Questions.Q21.Sheafification

/-! # A single finite étale tower with the field, ring and associated sheaf conclusions -/

@[expose] public section
noncomputable section
open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum Topology
open ScottishBookQuestions ScottishTwentyOne ScottishTwentyOne.Gauss

namespace LocalPerfectoid.ScottishBook

/-- Every characteristic-p perfectoid field admits the proposed tower
with perfectoid residue fields and nonperfectoid completion. -/
theorem problem21_etale (p : ℕ) [hp : Fact p.Prime] (K : Type)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [CharP K p] [IsPerfectoidField p K] : EtaleTowerCounterexample p K := by
  have : PerfectRing K p := isPerfectoidField_iff_perfectRing.mp inferInstance
  obtain ⟨s, hs⟩ := IsTateRing.exists_isPseudoUniformizer (A := K)
  let c := s ^ p
  have : Fact (‖c‖ < 1) := ⟨by
    rw [show c = s ^ p from rfl, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (isPseudoUniformizer_iff_norm_lt_one.mp hs).2 hp.out.ne_zero⟩
  refine ⟨A p c, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, D p c, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun i ↦ incl p c i (i + 1) (Nat.le_succ _),
    inclA p c, fun i ↦ affinoid_D p c i, fun i ↦ topologically_finite_type p c i,
    fun i ↦ incl_continuous p c _ _ (Nat.le_succ i), transition_scalar p c, ?_,
    stablySheafy_D p c, fun i ↦ full_pairs p c i s hs.isUnit rfl,
    inclA_embedding p c, fun i ↦ incl_compat p c _ _ (Nat.le_succ i),
    inclA_integral p c, dense_inclA p c, ?_,
    ramified_char p c, ramified_uniform p _ (norm_Z p c 0), origin_obstructed p c,
    no_model_after_sheafification p c, ?_, not_at_any_prime p c,
    (ScottishTwentyOne.Gauss.counterexample p c s hs rfl).2⟩
  · exact fun i ↦ incl_etale p c i _ (Nat.le_succ i) (level_etale p c i s hs.isUnit rfl)
  · apply (dense_integral_inclA p c).mono
    intro x hx
    obtain ⟨i, y, rfl⟩ := Set.mem_iUnion.mp hx
    exact ⟨i, y, rfl⟩
  · obtain ⟨x, _⟩ := origin_obstructed p c
    exact ⟨x.val, x.property⟩

open scoped ScottishBookTame.Model in
/-- Nonvacuity at every prime, witnessed over the completed algebraic
closure of the Laurent series field over the prime field. -/
theorem problem21_etale_exists (p : ℕ) [Fact p.Prime] :
    ∃ (K : Type) (_ : NontriviallyNormedField K) (_ : IsUltrametricDist K)
      (_ : CompleteSpace K) (_ : CharP K p), IsPerfectoidField p K ∧
        EtaleTowerCounterexample p K := by
  let K := ScottishBookTame.Model.K p
  have : IsPerfectoidField p K :=
    isPerfectoidField_iff_perfectRing.mpr (IsAlgClosed.perfectRing K p)
  exact ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, this, problem21_etale p K⟩

end LocalPerfectoid.ScottishBook
