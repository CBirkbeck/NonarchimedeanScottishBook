module
public import LocalPerfectoid.Questions.Q25.CoverBasis
public import TauCeti.RingTheory.Huber.Continuous.PowerBounded

/-! # Rank-one valuation tests for boundedness and precision on uniform charts -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace UniformSpace
open ScottishBook.Question26 LocalPerfectoid.Sparse LocalPerfectoid.ScottishBook.Step
open Huber.PairOfDefinition Model Local

variable {B : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B]
    (S : Pair B) (hS : IsSheafyForEveryPresentation S.plus)
    (Q : PairOfDefinition B) (hQ : Q.ringOfDefinition ≤ S.plus)

omit [IsUniformAddGroup B] [CompleteSpace B] [T2Space B] in
theorem pb_rank [IsUniform B] (x : B) : IsPowerBounded x ↔
    ∀ z : spa S.plus, @ValuativeRel.IsRankLeOne _ _ z.val.toValuativeRel →
      z.val.valuation x ≤ 1 := by
  obtain ⟨π, hπ⟩ := IsTateRing.exists_isPseudoUniformizer (A := B)
  constructor
  · intro h z hz
    let := z.val.toValuativeRel
    let _ : MulArchimedean (z.val.valuation.ValueGroup₀) :=
      MulArchimedean.comap MonoidWithZeroHom.ValueGroup₀.embedding.toMonoidHom
        MonoidWithZeroHom.ValueGroup₀.embedding_strictMono
    have hc := (isContinuous_def _).mp ((mem_spa_iff _ _).mp z.property).1
    exact hc.le_one_of_isPowerBounded hπ.isTopologicallyNilpotent
      (hπ.isUnit.map z.val.valuation).ne_zero h
  intro h
  rw [isPowerBounded_iff]
  refine ((isBounded_singleton (↑hπ.isUnit.unit⁻¹ : B)).mul
    IsUniform.isBounded_powerBoundedSubring).subset ?_
  rintro _ ⟨n, rfl⟩
  have hm : π * x ^ n ∈ powerBoundedSubring B := by
    apply mem_of_forall_vle_one (isOpen_powerBoundedSubring _)
    intro v hv
    have h' : v ∈ spa S.plus := (mem_spa_iff S.plus v).mpr
      ⟨((mem_spa_iff _ _).mp hv).1, fun a ha ↦ ((mem_spa_iff _ _).mp hv).2 a
        (S.isRingOfIntegralElements.le_powerBoundedSubring ha)⟩
    obtain ⟨w, hw, -, he⟩ := rank_one_above (⟨v, h'⟩ : spa S.plus)
    have hc := (isContinuous_def _).mp ((mem_spa_iff _ _).mp w.property).1
    apply (valuation_le_iff _ _ _).mp
    apply le_of_lt
    apply he
    rw [map_mul, map_pow, map_one]
    exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le
      (pow_le_one₀ zero_le (h w hw))) (hc.lt_one_of_isTopologicallyNilpotent
        hπ.isTopologicallyNilpotent)
  exact ⟨_, Set.mem_singleton _, _, hm, by simp only [← mul_assoc, hπ.isUnit.val_inv_mul, one_mul]⟩

omit [IsUniformAddGroup B] [CompleteSpace B] [T2Space B] in
theorem divisible_rank [IsUniform B] (x d : B) (hd : IsUnit d) :
    (∃ b : B, IsPowerBounded b ∧ x = d * b) ↔
    ∀ z : spa S.plus, @ValuativeRel.IsRankLeOne _ _ z.val.toValuativeRel →
      z.val.valuation x ≤ z.val.valuation d := by
  constructor
  · rintro ⟨b, hb, rfl⟩ z hz
    rw [map_mul]
    exact mul_le_of_le_one_right zero_le ((pb_rank S b).mp hb z hz)
  obtain ⟨b, hb⟩ := hd.dvd (a := x)
  intro h
  refine ⟨b, (pb_rank S b).mpr ?_, hb⟩
  intro z hz
  apply (mul_le_mul_iff_right₀ (pos_of_ne_zero (hd.map z.val.valuation).ne_zero)).mp
  rw [mul_one, ← map_mul, ← hb]
  exact h z hz

omit [IsUniformAddGroup B] [CompleteSpace B] [T2Space B] in
theorem difference_rank [IsUniform B] (p : ℕ) (x y d : B) (hd : IsUnit d) :
    (∃ b : B, IsPowerBounded b ∧ x - y ^ p = d ^ p * b) ↔
    ∀ z : spa S.plus, @ValuativeRel.IsRankLeOne _ _ z.val.toValuativeRel →
      z.val.valuation (x - y ^ p) ≤ z.val.valuation d ^ p := by
  simp only [divisible_rank S (x - y ^ p) _ (hd.pow p), map_pow]

end ScottishTwentyFive.Eventual.Rigid
end
