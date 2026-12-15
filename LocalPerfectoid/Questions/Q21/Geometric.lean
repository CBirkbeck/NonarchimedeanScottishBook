module

public import LocalPerfectoid.Questions.Q21.Challenge
public import LocalPerfectoid.Questions.Q21.AdicAtlas
public import LocalPerfectoid.Questions.Q21.GaussLimit

/-! # A sheafy counterexample from the finite étale tower -/

@[expose] public section
noncomputable section
open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum Topology
open ScottishTwentyOne ScottishTwentyOne.Gauss TopologicalSpace CategoryTheory Opposite

namespace ScottishBook.Question21

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

theorem no_neighbourhood (p : ℕ) [hp : Fact p.Prime] [CharP K p] (c : K)
    [Fact (‖c‖ < 1)] : NoPerfectoidNeighbourhood (A p c) := by
  obtain ⟨x,hx⟩ := missing_root p c
  refine ⟨x,?_⟩
  intro P U hu
  let R := A p c
  let S := powerBoundedSubring R
  let F := presentationLimitPresheafInCommRingCat P S
  let f : R →+* F.obj (op U) := (ScottishThirtyNine.Charts.Global.globalMap P S ≫
    F.map (homOfLE (le_top : U ≤ ⊤)).op).hom
  have : CharP R p := ramified_char p c
  exact (hx P).no_model U hu f

/-- The actual adic space has no perfectoid atlas, even at another prime. -/
theorem not_perfectoid_space (p : ℕ) [hp : Fact p.Prime] [CharP K p] [PerfectRing K p]
    (c : K) [Fact (‖c‖ < 1)] (s : K) (hs : IsPseudoUniformizer s) (he : c = s^p)
    (P : PairOfDefinition (A p c)) :
    (spectrum P).isAdic ∧ ∀ q, ¬ Question26.IsPerfectoidSpace q (spectrum P) := by
  have : CharP (A p c) p := ramified_char p c
  obtain ⟨x,hx⟩ := missing_root p c
  exact ⟨isAdic_presentationLimitPreAdicSpace_of_isSheafyRing P
    (isRingOfIntegralElements_powerBoundedSubring _) P.le_powerBoundedSubring
    (sheafy_limit p c s hs he).1,no_space p P x (hx P)⟩

set_option maxHeartbeats 1400000 in
/-- The canonical inverse-limit comparison and the geometric obstruction
hold simultaneously for this tower over any characteristic-p perfectoid field. -/
theorem sheafy_tower (p : ℕ) [hp : Fact p.Prime] (K : Type)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [CharP K p] [IsPerfectoidField p K] : SheafyTower p K := by
  have : PerfectRing K p := isPerfectoidField_iff_perfectRing.mp inferInstance
  obtain ⟨s,hs⟩ := IsTateRing.exists_isPseudoUniformizer (A := K)
  let c := s ^ p
  have : Fact (‖c‖ < 1) := ⟨by
    rw [show c = s ^ p from rfl, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (isPseudoUniformizer_iff_norm_lt_one.mp hs).2 hp.out.ne_zero⟩
  refine ⟨A p c, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, D p c, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    fun _ ↦ inferInstance, fun _ ↦ inferInstance, incl p c, inclA p c,
    incl_continuous p c, inclA_embedding p c, incl_compat p c,
    (limit_comparison p c).1, fun i ↦ affinoid_D p c i, fun i ↦ topologically_finite_type p c i,
    transition_scalar p c, ?_,
    stablySheafy_D p c, fun i ↦ full_pairs p c i s hs.isUnit rfl,
    inclA_integral p c, dense_inclA p c, ?_,
    ramified_char p c, stable_limit p c s hs rfl, (sheafy_limit p c s hs rfl).1,
    (sheafy_limit p c s hs rfl).2, no_neighbourhood p c, ?_, not_at_any_prime p c,
    (ScottishTwentyOne.Gauss.counterexample p c s hs rfl).2⟩
  · exact fun i ↦ incl_etale p c i _ (Nat.le_succ i) (level_etale p c i s hs.isUnit rfl)
  · apply (dense_integral_inclA p c).mono
    intro x hx
    obtain ⟨i, y, rfl⟩ := Set.mem_iUnion.mp hx
    exact ⟨i,y,rfl⟩
  · obtain ⟨x,_⟩ := origin_obstructed p c
    exact ⟨x.val,x.property⟩


open scoped ScottishBookTame.Model in
theorem sheafy_tower_all : TowerStatement := by
  intro p hp
  let K := ScottishBookTame.Model.K p
  have : IsPerfectoidField p K :=
    isPerfectoidField_iff_perfectRing.mpr (IsAlgClosed.perfectRing K p)
  exact ⟨fun L _ _ _ _ _ ↦ sheafy_tower p L,
    ⟨K,inferInstance,inferInstance,inferInstance,inferInstance,this,sheafy_tower p K⟩⟩

end ScottishBook.Question21
end
