module
public import LocalPerfectoid.Questions.Q25.PathTest

/-! # Characterizing perfectoid dynamical limits by inequalities on X -/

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

open CategoryTheory Opposite

variable {X Y Z : PreAdicSpace.{0}} {F : X ⟶ X} (T : PathCone F Y)
    (w : aff S Q hQ ⟶ Y)

variable (p : ℕ) [Fact p.Prime]

/-- The only data involving the limit are sheafy charts with dense
finite-stage sections and a bounded family of such sections. All path
comparisons are taken on the original space X. -/
def PathCover : Prop :=
  ∀ y : Y, ∃ (B : Type) (_ : CommRing B) (_ : UniformSpace B) (_ : IsUniformAddGroup B)
    (_ : IsTopologicalRing B) (_ : IsTateRing B) (_ : CompleteSpace B) (_ : T2Space B)
    (S : Pair B) (_ : IsSheafyForEveryPresentation S.plus)
    (Q : PairOfDefinition B) (hQ : Q.ringOfDefinition ≤ S.plus)
    (w : aff S Q hQ ⟶ Y), IsOpenImmersion w ∧ y ∈ Set.range w.base ∧ Dense (T.images w) ∧
      IsBounded (smallImages S Q hQ T w) ∧ PathTest F (pathsOf S Q hQ T w) p

theorem path_cover_iff : PathCover T p ↔ PerfectCover T p := by
  constructor
  · intro h y
    obtain ⟨B, _, _, _, _, _, _, _, S, hS, Q, hQ, w, hw, hy, hd, ht⟩ := h y
    exact ⟨B, _, _, _, _, _, _, _, (path_iff_perfectoid S Q hQ T w p hd).mp ht,
      S, hS, Q, hQ, w, hw, hy, hd⟩
  intro h y
  obtain ⟨B, _, _, _, _, _, _, _, hp, S, hS, Q, hQ, w, hw, hy, hd⟩ := h y
  exact ⟨B, _, _, _, _, _, _, _, S, hS, Q, hQ, w, hw, hy, hd,
    (path_iff_perfectoid S Q hQ T w p hd).mpr hp⟩

theorem tilde_path_iff (hX : isSheafy X) (hY : isSheafy Y) :
    TildeCover T ∧ IsPerfectoidSpace p Y ↔ PathCover T p :=
  ((path_cover_iff T p).trans (perfect_cover_iff T p hX hY)).symm

theorem space_path_iff (hX : isSheafy X) (hY : isSheafy Y) (h : TildeCover T) :
    IsPerfectoidSpace p Y ↔ PathCover T p := by
  rw [← tilde_path_iff T p hX hY, and_iff_right h]

end ScottishTwentyFive.Eventual.Rigid
end
