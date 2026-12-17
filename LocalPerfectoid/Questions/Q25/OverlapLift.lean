module
public import LocalPerfectoid.Questions.Q25.Unique

/-! # Local lifts by simultaneous path containment and rational refinement -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace Opposite
open ScottishBook.Question26 Model Local ScottishTwentyOne.Tilde

variable {X Y Z : PreAdicSpace.{0}}

variable (p : ℕ) [Fact p.Prime]
    {B : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B]
    [IsPerfectoidTateRing p B]
    (S : Pair B) (hS : IsSheafyForEveryPresentation S.plus)
    (Q : PairOfDefinition B) (hQ : Q.ringOfDefinition ≤ S.plus)
    (F : X ⟶ X) (L : ℕ → (aff S Q hQ ⟶ X)) (M : ℕ → (Y ⟶ X))
    (u : aff S Q hQ → Paths F.base) (v : Y → Paths F.base)
    (hu : Continuous u) (hv : IsOpenEmbedding v)
    (hl : ∀ x n, (u x).val n = (L n).base x)
    (hm : ∀ y n, (v y).val n = (M n).base y)

include hS hu hv hl hm in
/-- Shrinking the source chart once gives inclusion at every level. -/
theorem refine_overlap (x : aff S Q hQ) (hx : u x ∈ Set.range v) :
    ∃ (C : Type) (_ : CommRing C) (_ : UniformSpace C) (_ : IsUniformAddGroup C)
      (_ : IsTopologicalRing C) (_ : IsTateRing C) (_ : CompleteSpace C) (_ : T2Space C)
      (_ : IsPerfectoidTateRing p C) (R : Pair C) (_ : IsSheafyForEveryPresentation R.plus)
      (W : PairOfDefinition C) (hW : W.ringOfDefinition ≤ R.plus)
      (j : aff R W hW ⟶ aff S Q hQ), IsOpenImmersion j ∧ x ∈ Set.range j.base ∧
      (∀ n, Set.range (j ≫ L n).base ⊆ Set.range (M n).base) ∧ FractionDense j := by
  let O : Opens (spa S.plus) := ⟨u ⁻¹' Set.range v, hv.isOpen_range.preimage hu⟩
  obtain ⟨C, _, _, _, _, _, _, _, R, hR, W, hW, j, hj, hx', hO, hp, hf⟩ :=
    refine_top S hS Q hQ x O hx
  refine ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hp p inferInstance, R, hR, W, hW, j, hj, hx', ?_, hf⟩
  rintro n _ ⟨a, rfl⟩
  obtain ⟨b, hb⟩ : u (j.base a) ∈ Set.range v := hO (Set.mem_range_self _)
  refine ⟨b, ?_⟩
  rw [comp_base_apply, ← hm, ← hl, hb]

include hS hu hv hl hm in
/-- It suffices to solve the lifting problem for perfectoid affinoids whose
images are contained in the target stage by stage. -/
theorem lift_overlap
    (step : ∀ (C : Type) [CommRing C] [UniformSpace C] [IsUniformAddGroup C]
      [IsTopologicalRing C] [IsTateRing C] [CompleteSpace C] [T2Space C]
      [IsPerfectoidTateRing p C] (R : Pair C) (_ : IsSheafyForEveryPresentation R.plus)
      (W : PairOfDefinition C) (hW : W.ringOfDefinition ≤ R.plus)
      (j : aff R W hW ⟶ aff S Q hQ), IsOpenImmersion j →
      (∀ n, Set.range (j ≫ L n).base ⊆ Set.range (M n).base) →
      ∃ k : aff R W hW ⟶ Y, ∀ n, k ≫ M n = j ≫ L n)
    (x : aff S Q hQ) (hx : u x ∈ Set.range v) :
    ∃ U : Opens (aff S Q hQ), x ∈ U ∧
      ∃ f : (aff S Q hQ).restrict U.isOpenEmbedding ⟶ Y,
        ∀ n, f ≫ M n = (aff S Q hQ).ofRestrict U.isOpenEmbedding ≫ L n := by
  obtain ⟨C, _, _, _, _, _, _, _, hp, R, hR, W, hW, j, hj, hx', hr, -⟩ :=
    refine_overlap p S hS Q hQ F L M u v hu hv hl hm x hx
  obtain ⟨k, hk⟩ := step C R hR W hW j hj hr
  let U : Opens (aff S Q hQ) := ⟨Set.range j.base, j.isOpenEmbedding.isOpen_range⟩
  let i := IsOpenImmersion.isoRestrictOfRangeEq j (O := U) rfl
  have he : i.inv ≫ j = (aff S Q hQ).ofRestrict U.isOpenEmbedding :=
    IsOpenImmersion.isoRestrictOfRangeEq_inv_comp j (O := U) rfl
  refine ⟨U, hx', i.inv ≫ k, fun n ↦ ?_⟩
  rw [Category.assoc, hk, ← Category.assoc, he]

end ScottishTwentyFive.Eventual.Rigid
end
