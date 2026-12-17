module
public import LocalPerfectoid.Questions.Q25.PathCharts

/-! # Building a perfectoid tilde-limit from a family of dense charts -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace
open ScottishBook.Question26 Model Local ScottishTwentyOne.Tilde

variable {X : PreAdicSpace.{0}} {F : X ⟶ X} {p : ℕ} [Fact p.Prime]

/-- Keep the original dense charts in the resulting tilde-limit. -/
theorem assemble_charts {I : Type} (c : I → PerfectPathChart F p)
    (h : ∀ z : Paths F.base, ∃ i, z ∈ Set.range (c i).u)
    (hl : ∀ i j (x : (c i).A), (c i).u x ∈ Set.range (c j).u →
      ∃ U : Opens (c i).A, x ∈ U ∧
        ∃ f : (c i).A.restrict U.isOpenEmbedding ⟶ (c j).A,
          ∀ n, f ≫ (c j).L n = (c i).A.ofRestrict U.isOpenEmbedding ≫ (c i).L n) :
    ∃ (Y : PreAdicSpace.{0}) (T : PathCone F Y) (w : ∀ i, (c i).A ⟶ Y),
      TildeCover T ∧ IsPerfectoidSpace p Y ∧
      (∀ i, IsOpenImmersion (w i)) ∧ (∀ i n, w i ≫ T.level n = (c i).L n) ∧
      (∀ i x, T.points ((w i).base x) = (c i).u x) ∧
      (∀ y : Y, ∃ i, y ∈ Set.range (w i).base) := by
  obtain ⟨Y, hY, T, w, hw, he, hc⟩ := glue_paths F (fun i ↦ (c i).A) (fun i ↦ (c i).sheafy)
    (fun i ↦ (c i).L) (fun i ↦ (c i).hc) (fun i ↦ (c i).u)
    (fun i ↦ (c i).hu) (fun i ↦ (c i).hl) h
    (fun i j x y e ↦ hl i j x ⟨y, e.symm⟩) (fun i j ↦ (c i).unique (c j))
  have hp : PerfectCover T p := by
    intro y
    obtain ⟨i, x, hx⟩ := hc y
    refine ⟨(c i).B, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, (c i).S, (c i).hS, (c i).Q, (c i).hQ, w i, hw i,
      ⟨x, hx⟩, ?_⟩
    unfold PathCone.images
    simp_rw [he]
    exact (c i).hd
  refine ⟨Y, T, w, PerfectCover.tilde T p hp, PerfectCover.space T p hY hp, hw, he, ?_, hc⟩
  intro i x
  apply Subtype.ext
  funext n
  rw [T.at_level, (c i).hl]
  exact congrArg (fun a ↦ a.base x) (he i n)

end ScottishTwentyFive.Eventual.Rigid
end
