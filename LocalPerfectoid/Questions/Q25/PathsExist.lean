module
public import LocalPerfectoid.Questions.Q25.Assemble
public import LocalPerfectoid.Questions.Q25.AnalyticCharts
public import LocalPerfectoid.Questions.Q25.GeneralOverlap

/-! # Existence of a perfectoid tilde-limit by individual path charts -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace
open ScottishBook.Question26 Model Local ScottishTwentyOne.Tilde

variable {X : PreAdicSpace.{0}} {F : X ⟶ X} (p : ℕ) [Fact p.Prime]

/-- Every covering family of perfectoid path charts occurs on a single
perfectoid tilde-limit. No overlap maps are part of the input. -/
theorem realize_charts (hX : isSheafy X) (hc : HasAffineCharts X) {I : Type}
    (c : I → PerfectPathChart F p)
    (h : ∀ z : Paths F.base, ∃ i, z ∈ Set.range (c i).u) :
    ∃ (Y : PreAdicSpace.{0}) (T : PathCone F Y) (w : ∀ i, (c i).A ⟶ Y),
      TildeCover T ∧ IsPerfectoidSpace p Y ∧
      (∀ i, IsOpenImmersion (w i)) ∧ (∀ i n, w i ≫ T.level n = (c i).L n) ∧
      (∀ i x, T.points ((w i).base x) = (c i).u x) ∧
      (∀ y : Y, ∃ i, y ∈ Set.range (w i).base) := by
  refine assemble_charts c h ?_
  intro i j x hx
  exact overlap_general p (c j).S (c j).hS (c j).Q (c j).hQ (c i).S (c i).hS (c i).Q (c i).hQ
    hX F (c j).L (c i).L (c j).hc (c i).hc hc (c j).hd
    (c j).u (c i).u (c j).hu (c i).hu.continuous (c j).hl (c i).hl x hx

/-- No compatibility between the affine cover of the base and the dynamics is needed. -/
theorem perfect_tilde_of_local (hX : isSheafy X) (ha : HasAffineCharts X) (h : LocalPaths F p) :
    ∃ (Y : PreAdicSpace.{0}) (T : PathCone F Y), TildeCover T ∧ IsPerfectoidSpace p Y := by
  choose c hc using h
  obtain ⟨Y, T, _, ht, hp, _⟩ := realize_charts p hX ha c (fun z ↦ ⟨z, hc z⟩)
  exact ⟨Y, T, ht, hp⟩

/-- Existence of a global perfectoid tilde-limit is equivalent to
finding a single compatible dense chart about each individual path. -/
theorem perfect_tilde_iff (hX : isSheafy X) (hc : HasAffineCharts X) :
    (∃ (Y : PreAdicSpace.{0}) (T : PathCone F Y), TildeCover T ∧ IsPerfectoidSpace p Y) ↔
      LocalPaths F p :=
  ⟨fun ⟨_, T, h, hY⟩ ↦ local_paths_of_tilde p T hX h hY, perfect_tilde_of_local p hX hc⟩

/-- One chart per path supplies charts in arbitrarily small opens. -/
theorem local_paths_iff_basis (hX : isSheafy X) (hc : HasAffineCharts X) :
    LocalPaths F p ↔ LocalPathBasis F p := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.localPaths⟩
  obtain ⟨Y, T, ht, hY⟩ := perfect_tilde_of_local p hX hc h
  exact local_basis_of_tilde p T hX ht hY

/-- The chart criterion in the category of analytic adic spaces. -/
theorem analytic_tilde_iff {A : AdicSpace.{0}} (f : A ⟶ A) (ha : A.IsAnalytic) :
    (∃ (Y : PreAdicSpace.{0}) (T : PathCone f.hom Y), TildeCover T ∧ IsPerfectoidSpace p Y) ↔
      LocalPaths f.hom p :=
  perfect_tilde_iff p A.property.isSheafy (affine_charts_iff.mpr ha)

end ScottishTwentyFive.Eventual.Rigid
end
