module
public import LocalPerfectoid.Questions.Q25.LoneTest
public import LocalPerfectoid.Questions.Q25.PathCharts

/-! # A criterion on uniform affinoid charts with no global cone -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace UniformSpace
open ScottishBook.Question26 LocalPerfectoid.Sparse LocalPerfectoid.ScottishBook.Step
open Huber.PairOfDefinition Model Local

variable {X : PreAdicSpace.{0}} (F : X ⟶ X) (p : ℕ) [Fact p.Prime]

/-- Each path has a neighbourhood modelled by a complete uniform Tate pair,
with the power test imposed solely on finite-level sections of X.
Sheafiness follows from the test. -/
def UniformLocalPaths : Prop :=
  ∀ z : Paths F.base, ∃ (B : Type) (_ : CommRing B) (_ : UniformSpace B) (_ : IsUniformAddGroup B)
    (_ : IsTopologicalRing B) (_ : IsTateRing B) (_ : CompleteSpace B) (_ : T2Space B)
    (_ : IsUniform B) (S : Pair B)
    (Q : PairOfDefinition B) (hQ : Q.ringOfDefinition ≤ S.plus)
    (L : ℕ → (aff S Q hQ ⟶ X)) (u : aff S Q hQ → Paths F.base),
      (∀ n, L (n + 1) ≫ F = L n) ∧ IsOpenEmbedding u ∧ (∀ x n, (u x).val n = (L n).base x) ∧
      Dense (⋃ n, imageSections (L n)) ∧ z ∈ Set.range u ∧
      PathTest F (Set.range u) p

theorem uniform_local_paths_iff : UniformLocalPaths F p ↔ LocalPaths F p := by
  constructor
  · intro h z
    obtain ⟨B, _, _, _, _, _, _, _, _, S, Q, hQ, L, u, hc, hu, hl, hd, hz, ht⟩ := h z
    have hp := (lone_path_iff S Q hQ F L hc u hl p hd).mp ht
    have : IsStablyUniform B := LocalPerfectoid.ScottishBook.Step.stable p B
    let c : PerfectPathChart F p := {
      B := B
      S := S
      hS := isSheafyForEveryPresentation_of_isStablyUniform S.isRingOfIntegralElements
      Q := Q
      hQ := hQ
      L := L
      hc := hc
      u := u
      hu := hu
      hl := hl
      hd := hd }
    exact ⟨c, hz⟩
  intro h z
  obtain ⟨c, hz⟩ := h z
  have hu : IsUniform c.B := IsPerfectoidTateRing.isUniform p
  exact ⟨c.B, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hu, c.S, c.Q, c.hQ, c.L, c.u, c.hc, c.hu, c.hl, c.hd, hz,
    (lone_path_iff c.S c.Q c.hQ F c.L c.hc c.u c.hl p c.hd).mpr c.perf⟩

end ScottishTwentyFive.Eventual.Rigid
end
