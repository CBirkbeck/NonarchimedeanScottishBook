module

public import LocalPerfectoid.Questions.Q25.SectionTest
public import LocalPerfectoid.Questions.Q25.PointBound

/-! # A uniform inequality on rank-one points for finite-level sections -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace
open ScottishBook.Question26 Model Local ScottishTwentyOne.Tilde

variable {B : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B]
    (S : Pair B) {p : ℕ} [hp : Fact p.Prime] {D : Set B}

def RankBound (x : B) : Prop :=
  ∀ z : spa S.plus, @ValuativeRel.IsRankLeOne _ _ z.val.toValuativeRel →
    z.val.valuation x ≤ 1

omit [IsUniformAddGroup B] [CompleteSpace B] [T2Space B] in
lemma rankBound_of_pb {x : B} (h : IsPowerBounded x) : RankBound S x := by
  obtain ⟨π, hπ⟩ := IsTateRing.exists_isPseudoUniformizer (A := B)
  intro z hz
  let := z.val.toValuativeRel
  let _ : MulArchimedean (z.val.valuation.ValueGroup₀) :=
    MulArchimedean.comap MonoidWithZeroHom.ValueGroup₀.embedding.toMonoidHom
      MonoidWithZeroHom.ValueGroup₀.embedding_strictMono
  have hc := (isContinuous_def _).mp ((mem_spa_iff _ _).mp z.property).1
  exact hc.le_one_of_isPowerBounded hπ.isTopologicallyNilpotent
    (hπ.isUnit.map z.val.valuation).ne_zero h

/-- One modulus works for all finite-level sections on this chart. -/
def RankTest (D : Set B) (p : ℕ) : Prop :=
  IsBounded {x ∈ D | RankBound S x} ∧
  ∃ v ∈ D, IsPseudoUniformizer v ∧ RankBound S v ∧
    (∀ z : spa S.plus, @ValuativeRel.IsRankLeOne _ _ z.val.toValuativeRel →
      z.val.valuation (p : B) ≤ z.val.valuation v ^ p) ∧
    ∀ x ∈ D, RankBound S x → ∃ y ∈ D, RankBound S y ∧
      ∀ z : spa S.plus, @ValuativeRel.IsRankLeOne _ _ z.val.toValuativeRel →
        z.val.valuation (x - y ^ p) ≤ z.val.valuation v ^ p

omit [IsUniformAddGroup B] [CompleteSpace B] [T2Space B] hp in
lemma rank_section [IsUniform B] : RankTest S D p ↔ SectionTest D p := by
  have he (x : B) : RankBound S x ↔ IsPowerBounded x := (pb_rank S x).symm
  unfold RankTest SectionTest
  simp only [he]
  refine and_congr_right fun _ ↦ exists_congr fun v ↦ and_congr_right fun _ ↦
    and_congr_right fun hv ↦ and_congr_right fun _ ↦ and_congr ?_ ?_
  · simpa only [map_pow] using (divisible_rank S (p : B) _ (hv.isUnit.pow p)).symm
  exact forall_congr' fun x ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
    exists_congr fun y ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      (difference_rank S p x y v hv.isUnit).symm

theorem rank_iff (hD : Dense D) :
    IsPerfectoidTateRing p B ↔ RankTest S D p := by
  rw [section_iff hD]
  constructor
  · intro h
    have := (uniform_dense hD).mpr h.1
    exact (rank_section S).mpr h
  intro h
  have := (uniform_dense hD).mpr (h.1.subset fun _ hx ↦ ⟨hx.1, rankBound_of_pb S hx.2⟩)
  exact (rank_section S).mp h

end ScottishTwentyFive.Eventual.Rigid
end
